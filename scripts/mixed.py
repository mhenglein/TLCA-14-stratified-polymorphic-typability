#!/usr/bin/env python3
"""Two closures for MixedClose.test. Each slot gets its own first projection.

Example: python3 scripts/mixed.py 2 '{"r":2,"x":2,"z":3,"y":2}' \
    '[["x","y"],["r","x"],["r","z"]]'
"""

import argparse
import json


def comparisons(arities, entries):
    # The first slot is vertex 0. Remaining vertices follow in preorder.
    slots = {name: i for i, name in enumerate(arities)}
    links, calls = set(), {}
    count = len(slots)

    def visit(t):
        nonlocal count
        v = count
        count += 1
        if isinstance(t, str) and t in slots:
            links.add((slots[t], 0, v, 0))
        elif isinstance(t, list) and len(t) == 1:
            links.add((visit(t[0]), 0, v, 1))
        elif isinstance(t, list) and len(t) == 2:
            f, arg = map(visit, t)
            links.add((f, 1, v, 0))
            calls[f] = arg
        else:
            raise ValueError("Expected a declared name, [body] or [operator, argument]")
        return v

    for entry in entries:
        visit(entry)
    return count, links, calls


def balanced(count, links):
    adjacency = [[] for _ in range(count)]
    for u, i, v, j in links:
        adjacency[u].append((v, j - i))
        adjacency[v].append((u, i - j))
    height = {}
    for start in range(count):
        if start in height:
            continue
        height[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, step in adjacency[u]:
                expected = height[u] + step
                if v not in height:
                    height[v] = expected
                    stack.append(v)
                elif height[v] != expected:
                    return False
    return True


def check(order, arities, entries):
    """Return the first failed condition, or ACCEPT."""
    if type(order) is not int or order < 2:
        raise ValueError("Expected integer order >= 2")
    if not isinstance(arities, dict) or any(
        not isinstance(name, str) or type(s) is not int or s < order
        for name, s in arities.items()
    ):
        raise ValueError("Declare each slot by name with an integer arity >= order")
    if not isinstance(entries, list):
        raise ValueError("Expected a list of entries")
    count, links, calls = comparisons(arities, entries)
    bound = max(count - 1, 0) * max(arities.values(), default=1)
    marks = {(i, 0, s) for i, s in enumerate(arities.values())}

    # Each round starts at all earlier marks, including both endpoints
    # of comparisons activated for the first time in this round.
    while True:
        links.update((calls[u], 0, u, s) for u, d, s in marks if not d and u in calls)
        if not balanced(count, links):
            return "CYCLE"
        more = set()
        for u, i, v, j in links:
            for w, d, s in marks:
                if d > bound:
                    continue
                if u == w and d >= i:
                    more.add((v, j + d - i, s))
                if v == w and d >= j + order - 1:
                    more.add((u, i + d - j, s))
        if more <= marks:
            break
        marks.update(more)

    # For the second closure the orientation no longer matters.
    # Both endpoints must already be marked.
    at = {}
    for u, d, s in marks:
        at.setdefault((u, d), set()).add(s)
    need = {(u, 0) for u in calls if (u, 0) in at}
    neighbors = {p: set() for p in at}
    for u, i, v, j in links:
        for w, d in at:
            q = (v, j + d - i)
            if w == u and d >= i and q in at:
                neighbors[u, d].add(q)
                neighbors[q].add((u, d))
    pending = list(need)
    while pending:
        p = pending.pop()
        if len(at[p]) > 1:
            return "CONFLICT"
        for q in neighbors[p] - need:
            need.add(q)
            pending.append(q)
    return "ACCEPT"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("arities", type=json.loads)
    parser.add_argument("entries", type=json.loads)
    args = parser.parse_args()
    try:
        result = check(args.order, args.arities, args.entries)
    except ValueError as error:
        parser.error(str(error))
    print("ACCEPT" if result == "ACCEPT" else "REJECT " + result)
