#!/usr/bin/env python3
"""Illustration of TailClose.test for a list of first-projection trees.

Pass the order, common arity and a JSON list. Inside the list a string is a
slot, [t] adds an unused lambda and [f,t] applies f to t. Only named slots
are included. Each name denotes a distinct binder supplied by the same P.
"""

import argparse
from collections import deque
import json


def balanced(edges):
    """Assign relative heights once per component and check every edge."""
    heights = {}
    for start in edges:
        if start in heights:
            continue
        heights[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v, change, _ in edges[u]:
                expected = heights[u] + change
                if v not in heights:
                    heights[v] = expected
                    stack.append(v)
                elif heights[v] != expected:
                    return False
    return True


def accepts(order, arity, entries):
    if type(order) is not int or order < 2 or type(arity) is not int or arity < 1:
        raise ValueError("Use integer order >= 2 and integer arity >= 1")
    if not isinstance(entries, list):
        raise ValueError("Expected a list of entries")
    edges = {}
    calls = {}

    def compare(a, i, b, j):
        # At a position d the forward step needs d >= i. The reverse
        # step needs d >= j + order - 1, measured from the compared tail.
        edges[a].append((b, j - i, i))
        edges[b].append((a, i - j, j + order - 1))

    def visit(t):
        v = len(edges)  # Occurrences are integers. Slot names are strings.
        edges[v] = []
        if isinstance(t, str):
            edges.setdefault(t, [])
            compare(t, 0, v, 0)
        elif isinstance(t, list) and len(t) == 1:
            compare(visit(t[0]), 0, v, 1)
        elif isinstance(t, list) and len(t) == 2:
            f, a = map(visit, t)
            compare(f, 1, v, 0)
            calls[f] = a
        else:
            raise ValueError("Expected a slot name, [body] or [operator, argument]")
        return v

    for entry in entries:
        visit(entry)
    if order > arity:
        return True
    pending = deque((v, 0) for v in edges if isinstance(v, str))
    seen = {v: set() for v in edges}
    limit = (len(edges) - 1) * arity
    while pending:
        v, d = pending.popleft()
        if d in seen[v]:
            continue
        if d > limit:
            return False
        if d == 0 and v in calls:
            a = calls[v]
            compare(a, 0, v, arity)
            if not balanced(edges):
                return False
            # Either endpoint may already have sent earlier positions.
            pending.extend((v, arity + j) for j in seen[a])
            pending.extend((a, j - arity) for j in seen[v] if j >= arity + order - 1)
        seen[v].add(d)
        pending.extend((w, d + shift) for w, shift, start in edges[v] if d >= start)
    return balanced(edges)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("arity", type=int)
    parser.add_argument("entries", type=json.loads)
    args = parser.parse_args()
    try:
        result = accepts(args.order, args.arity, args.entries)
    except ValueError as error:
        parser.error(str(error))
    print("ACCEPT" if result else "REJECT")
