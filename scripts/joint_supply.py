#!/usr/bin/env python3
"""Compare shared bindings in the fragment of JointSupply.agreement.

python3 scripts/joint_supply.py 2 '{"X":2,"Z":3,"Y":2}' \
    '[["fn","f","x",["x","Y"],["let","_",["f","X"],["f","Z"]]]]'

A name denotes a variable, [t] adds an unused lambda, [f,a] applies f
to a. ["let",x,a,b] and ["fn",f,x,b,t] mean (λx.b) a and (λf.t) (λx.b).
They select a value or a function binding. Ordinary lexical scope applies.
Each slot arity includes the first argument. An unsupported input raises
ValueError and has no verdict.
"""

import argparse
import json
from collections import deque


def _name(x):
    if not isinstance(x, str):
        raise ValueError("Expected a string for a binder")
    return object()  # lexical identity, independent of spelling


def _parse(t, names):
    match t:
        case str() if t in names:
            return ("v", names[t])
        case [b]:
            return ("delay", _parse(b, names))
        case [f, a]:
            return ("app", _parse(f, names), _parse(a, names))
        case ["let", x, a, b]:
            i = _name(x)
            return ("let", i, _parse(a, names), _parse(b, names | {x: i}))
        case ["fn", f, x, b, t]:
            i, j = _name(f), _name(x)
            return ("fn", i, j, _parse(b, names | {x: j}), _parse(t, names | {f: i}))
        case _:
            raise ValueError("Expected a variable in scope, delay, application, let or fn")


def _nodes(t):
    yield t
    for part in t[1:]:
        if isinstance(part, tuple):
            yield from _nodes(part)


def _free(t):
    match t:
        case ("v", i):
            return {i}
        case ("delay", a):
            return _free(a)
        case ("app", f, a):
            return _free(f) | _free(a)
        case ("let", i, a, b):
            return _free(a) | (_free(b) - {i})
        case ("fn", i, j, b, t):
            return (_free(b) - {j}) | (_free(t) - {i})
    raise AssertionError(t)


def _loose(t, i):
    return all(u[0] != "check" or u[1] is not i for u in _nodes(t))


def _origin(t):
    match t:
        case ("v", i):
            return i, 0
        case ("app", f, _):
            if head := _origin(f):
                return head[0], head[1] + 1
        case ("let", i, a, b):
            outer = _origin(b)
            if outer is None or outer[0] is not i:
                return outer
            if _loose(b, i) and (inner := _origin(a)):
                return inner[0], inner[1] + outer[1]
    return None


def _acts(t, x, j):
    return any((o := _origin(u)) and o[0] is x and o[1] >= j for u in _nodes(t))


def _delayed(t, count):
    for _ in range(count):
        if t[0] != "delay":
            return False
        t = t[1]
    return True


class _Function(tuple):
    """Retain the rule and any selected call for optional Lean proof export."""

    def __new__(cls, graph, rule, call):
        result = super().__new__(cls, graph)
        result.rule = rule
        result.call = call
        return result


def _compile(n, env, term):
    """Enumerate certificates as needed. Every recursive call uses a proper subtree."""
    match term:
        case ("v", i):
            if env[i] is None:
                yield term
        case ("delay", b):
            for e in _compile(n, env, b):
                yield ("delay", e)
        case ("let", i, a, b):
            for e in _compile(n, env, a):
                for u in _compile(n, env | {i: None}, b):
                    yield ("let", i, e, u)
        case ("app", ("v", i), a) if env[i] is not None:
            mode, data = env[i]
            for e in _compile(n, env, a):
                if mode == "head" and _origin(e) == data:
                    yield ("let", object(), e, ("v", i))
                if mode == "input" and _delayed(a, n - 3):
                    yield ("check", data, i, e)
        case ("app", f, a):
            for u in _compile(n, env, f):
                for e in _compile(n, env, a):
                    yield ("app", u, e)
        case ("fn", i, x, b, t):
            for h in _compile(n, env | {x: None}, b):
                if _acts(h, x, n - 1):
                    for z in _compile(n, env | {i: ("input", x)}, t):
                        if not _loose(z, x):
                            yield _Function(("let", x, ("blank",), ("let", i, h, z)), "shared", None)
            for call in _nodes(t):
                if call[:2] != ("app", ("v", i)):
                    continue
                a = call[2]
                # This actual call can be lifted to the surrounding scope.
                if not _free(a) <= env.keys():
                    continue
                for e in _compile(n, env, a):
                    for h in _compile(n, env | {x: None}, b):
                        head = _origin(e)
                        if head and _origin(h) and _loose(h, x):
                            for z in _compile(n, env | {i: ("head", head)}, t):
                                yield _Function(("let", i, ("let", x, e, h), z), "fn", call)


def elaborate(order, arities, entries):
    """Find one syntactic certificate per entry, retaining the untyped sources."""
    if type(order) is not int or order < 2:
        raise ValueError("Expected an integer order of at least two")
    if not isinstance(arities, dict) or any(
        not isinstance(x, str) or type(s) is not int or s < order for x, s in arities.items()
    ):
        raise ValueError("Declare each slot by name with an integer arity >= order")
    if not isinstance(entries, list):
        raise ValueError("Expected a list of entries")
    names = {x: _name(x) for x in arities}
    slots = {x: i for i, x in enumerate(names.values())}
    trees = []
    for index, entry in enumerate(entries):
        t = _parse(entry, names)
        e = next(_compile(order, dict.fromkeys(slots), t), None)
        if e is None:
            raise ValueError(f"Entry {index} is outside the supported binding rules")
        trees.append((t, e))
    return slots, trees


def comparisons(order, arities, entries):
    """Build a forest in preorder. A link (u,i,v,j) compares u[i:] to v[j:]."""
    slots, trees = elaborate(order, arities, entries)
    links, calls = [], {}
    count = len(slots)

    def visit(t, scope):
        nonlocal count
        root = count
        count += 1
        match t:
            case ("blank",):
                pass
            case ("v", i):
                links.append((scope[i], 0, root, 0))
            case ("delay", a):
                links.append((visit(a, scope), 0, root, 1))
            case ("app", f, a):
                op = visit(f, scope)
                calls[op] = visit(a, scope)
                links.append((op, 1, root, 0))
            case ("let", i, a, b):
                arg = visit(a, scope)
                result = visit(b, scope | {i: arg})
                links.append((result, 0, root, 0))
            case ("check", i, j, a):
                links.append((visit(a, scope), 0, scope[i], 0))
                links.append((scope[j], 0, root, 0))
            case _:
                raise AssertionError(t)
        return root

    for _, e in trees:
        visit(e, slots)
    return count, links, calls


class _Equations:
    """Store h[v] - h[parent[v]] and reject inconsistent cycles on insertion."""

    def __init__(self, count):
        self.parent = list(range(count))
        self.weight = [1] * count
        self.delta = [0] * count

    def find(self, v):
        height = 0
        while v != self.parent[v]:
            height += self.delta[v]
            v = self.parent[v]
        return v, height

    def add(self, u, i, v, j):
        a, hu = self.find(u)
        b, hv = self.find(v)
        difference = hu - i + j - hv
        if a == b:
            return difference == 0
        if self.weight[a] < self.weight[b]:
            a, b, difference = b, a, -difference
        self.parent[b] = a
        self.delta[b] = difference
        self.weight[a] += self.weight[b]
        return True


def _solve(order, arities, count, initial, calls):
    """Work queue for marks and new comparisons, then traverse marked positions."""
    limit = max(0, count - 1) * max(arities.values(), default=1)
    heights = _Equations(count)
    marks = [dict() for _ in range(count)]
    edges = [[] for _ in range(count)]
    pending = deque((i, 0, s) for i, s in enumerate(arities.values()))

    def send(d, s, i, v, j, threshold):
        if threshold <= d <= limit:
            pending.append((v, d - i + j, s))

    def link(u, i, v, j):
        if not heights.add(u, i, v, j):
            return False
        # An activated comparison must also transmit all earlier marks.
        for x, a, y, b, barrier in ((u, i, v, j, i), (v, j, u, i, j + order - 1)):
            edges[x].append((a, y, b, barrier))
            for d, labels in marks[x].items():
                for s in labels:
                    send(d, s, a, y, b, barrier)
        return True

    if not all(link(*e) for e in initial):
        return "CYCLE"
    while pending:
        u, d, s = pending.popleft()
        labels = marks[u].setdefault(d, set())
        if s in labels:
            continue
        labels.add(s)
        for edge in edges[u]:
            send(d, s, *edge)
        if d == 0 and u in calls and not link(calls[u], 0, u, s):
            return "CYCLE"

    # The second traversal ignores direction and the reverse barrier.
    required = [(u, 0) for u in calls if 0 in marks[u]]
    seen = set()
    while required:
        u, d = required.pop()
        if (u, d) in seen:
            continue
        seen.add((u, d))
        if len(marks[u][d]) > 1:
            return "CONFLICT"
        for i, v, j, _ in edges[u]:
            if d >= i and d - i + j in marks[v]:
                required.append((v, d - i + j))
    return "ACCEPT"


def check(order, arities, entries):
    """Return ACCEPT, CYCLE or CONFLICT. No answer for unsupported syntax."""
    return _solve(order, arities, *comparisons(order, arities, entries))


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
