"""Direct syntax colouring at order two. See notes/order-two.md for completeness.

Terms are de Bruijn indices, singleton tuples for abstraction and pairs for
application. A list entry is a tuple of marked words. The empty string hits
the root. No types, substitution values or external graph are inputs.
"""
from itertools import product
import json

LISTS = (
    (), (("",),), (("L",),), (("R",),), (("L", "R"),),
    (("UL",),), (("UR",),), (("UL",), ("R",)), (("UR",), ("L",))
)


def failure(edges, ties, tests):
    """Compute least downward matching, then search for forbidden walks."""
    parent = {}

    def root(i):
        while i in parent:
            i = parent[i]
        return i

    def merge(i, j):
        a, b = root(i), root(j)
        if a != b:
            parent[b] = a
            return True
        return False

    for i, j in ties:
        merge(i, j)
    while True:
        graph = {}
        changed = False
        for i, label, children in edges:
            src = root(i)
            if src in graph:
                other, targets = graph[src]
                if other != label:
                    return "clash"
                for u, v in zip(children, targets, strict=True):
                    changed |= merge(u, v)
            else:
                graph[src] = label, children
        if not changed:
            break

    # The count of removed vertices detects cycles even on a partial graph.
    outgoing = {}
    degree = {}
    for i, (_, targets) in graph.items():
        outgoing[i] = [root(v) for v in targets]
        degree.setdefault(i, 0)
        for j in outgoing[i]:
            degree[j] = degree.get(j, 0) + 1
    ready = [v for v in degree if degree[v] == 0]
    visited = 0
    while ready:
        v = ready.pop()
        visited += 1
        for w in outgoing.get(v, ()):
            degree[w] -= 1
            if not degree[w]:
                ready.append(w)
    if visited < len(degree):
        return "cycle"

    seen = set()
    todo = [(root(v), kind, x) for v, kind, x in tests]
    while todo:
        v, kind, x = todo.pop()
        if (v, kind, x) in seen or v not in graph:
            continue
        seen.add((v, kind, x))
        label, _ = graph[v]
        if kind == "ban" and label == ("dot", x):
            return "colour"
        if kind == "scope" and label[0] == "ref" and label[1] >= x:
            return "escape"
        if kind == "scope" and label == "U":
            x += 1
        todo.extend((w, kind, x) for w in outgoing[v])
    return None


def slots(t):
    if isinstance(t, int):
        if t < 0:
            raise ValueError("negative variable")
        return t + 1
    if len(t) == 1:
        return max(0, slots(t[0]) - 1)
    f, a = t
    return max(slots(f), slots(a))


def search(t):
    """Return one successful colouring, or None after all choices fail."""
    edges, ties, tests, sites = [], [], [], []
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    def tree(t, env, outside, loc, function=False):
        inside = new()
        lam = isinstance(t, tuple) and len(t) == 1
        ups = ((),) if function or not loc else LISTS
        downs = ((),) if lam or not loc else LISTS
        sites.append((loc, env, inside, outside, tuple(product(ups, downs))))
        if lam:
            binder, body = new(), new()
            edges.append((inside, "LR", (binder, body)))
            tests.append((binder, "scope", 0))
            tree(t[0], (binder,) + env, body, loc + "B")
        elif isinstance(t, int):
            ties.append((env[t], inside))
        else:
            fn, arg = new(), new()
            edges.append((fn, "LR", (arg, inside)))
            tree(t[1], env, arg, loc + "A")
            tree(t[0], env, fn, loc + "F", True)

    def entry(v, b, words, env, marker):
        c, common = new(), new()
        edges.append((v, "U", (c,)))
        if marker is None:
            tests.append((common, "scope", 0))
        else:
            edges.append((common, ("dot", marker), ()))
            tests.extend((slot, "ban", marker) for slot in env)

        def descend(i, j, paths, d):
            if not paths:
                ties.append((i, j))
                tests.append((i, "scope", d) if marker is None else (i, "ban", marker))
            elif "" in paths:
                edges.append((i, ("ref", d), ()))
                ties.append((j, common))
            else:
                label = "U" if paths[0].startswith("U") else "LR"
                ls, rs = [tuple(new() for _ in label) for _ in range(2)]
                edges.extend(((i, label, ls), (j, label, rs)))
                for k, a, b in zip(label, ls, rs, strict=True):
                    descend(a, b, tuple(w[1:] for w in paths if w[0] == k), d + (k == "U"))

        descend(c, b, words, 0)

    free = tuple(new() for _ in range(slots(t)))
    tests.extend((v, "scope", 0) for v in free)
    tree(t, free, new(), "")
    colours, depths, rejected = {}, {"": 0}, {}

    def extend(index):
        nonlocal count
        if index == len(sites):
            return dict(colours)
        loc, env, inside, outside, choices = sites[index]
        start = depths[loc[:-1]]
        for up, down in choices:
            saved = count, len(edges), len(ties), len(tests)
            colours[loc] = up, down
            depths[loc] = start + len(up)
            a, b = inside, outside
            for w in down:
                target = new()
                entry(a, target, w, env, None)
                a = target
            for j, w in enumerate(up, start + 1):
                target = new()
                entry(b, target, w, env, j)
                b = target
            ties.append((a, b))
            reason = failure(edges, ties, tests)
            if reason is None:
                found = extend(index + 1)
                if found is not None:
                    return found
            else:
                rejected[reason] = rejected.get(reason, 0) + 1
            count, e, v, g = saved
            del edges[e:], ties[v:], tests[g:]
        return None

    return extend(0), rejected


I = (0,)
D = ((0, 0),)
P2 = ((1,),)


if __name__ == "__main__":
    expected = {"x x": True, "I I": True, "D I": True, "D P2": False}
    observed = {}
    for label, term in (("x x", (0, 0)), ("I I", (I, I)), ("D I", (D, I)), ("D P2", (D, P2))):
        witness, reasons = search(term)
        observed[label] = witness is not None
        if witness is None:
            print(label, "NO", reasons)
        else:
            print(label, "YES", {k: v for k, v in witness.items() if any(v)})
    print(json.dumps({"status": "PASS" if observed == expected else "FAIL",
                      "summary": "Order-two walk test on four exact controls",
                      "observed": observed, "expected": expected}))
