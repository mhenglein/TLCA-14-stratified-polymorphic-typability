#!/usr/bin/env python3
"""Emit a Lean proof about the full machine on a concrete joint_supply input.

Use the same arguments as joint_supply.py. Lean must check the resulting
source before it counts as evidence. No native reduction or proof holes.
"""

import argparse
import json
from collections import deque

if __package__:
    from . import joint_supply as joint
else:
    import joint_supply as joint


def _term(t, scope):
    match t:
        case ("v", i):
            return f"(.var {scope.index(i)})"
        case ("delay", a):
            return f"(Term.discard {_term(a, scope)})"
        case ("app", f, a):
            return f"(.app {_term(f, scope)} {_term(a, scope)})"
        case ("let", i, a, b):
            return f"(.app (.lam {_term(b, [i] + scope)}) {_term(a, scope)})"
        case ("short", i, rs, t):
            args = ", ".join(_term(r, scope) for r in rs)
            return f"(.app (.lam {_term(t, [i] + scope)}) (Short.supply [{args}]))"
        case ("fn", i, x, b, t):
            return f"(.app (.lam {_term(t, [i] + scope)}) (.lam {_term(b, [x] + scope)}))"
    raise AssertionError(t)


def _entries(n, rs, scope):
    result = ".nil"
    for t in reversed(rs):
        result = f"(.cons {_steps(n, t, scope)} {result})"
    return result


def _uses(j, i, t, scope):
    def visit(u, sc=scope):
        return _uses(j, i, u, sc)
    match t:
        case ("v", k):
            return f"(.var (k := {scope.index(k)}) (by decide))"
        case ("delay", b):
            return f"(.lam {visit(b, [None] + scope)})"
        case ("app", ("v", k), a) if k is i:
            arg = joint._payload(j, a)
            return f"(.call (t := {_term(arg, scope)}) {visit(arg)})"
        case ("app", f, a):
            return f"(.app {visit(f)} {visit(a)})"
        case ("let", k, a, b):
            return f"(.app (.lam {visit(b, [k] + scope)}) {visit(a)})"
        case ("fn", k, x, b, a):
            return f"(.app (.lam {visit(a, [k] + scope)}) (.lam {visit(b, [x] + scope)}))"
    raise AssertionError(t)


def _steps(n, t, scope):
    if t == joint._release(n, t):
        return ".nil"

    def visit(u, sc=scope):
        return _steps(n, u, sc)
    match t:
        case ("short", i, rs, b):
            args = ", ".join(_term(joint._release(n, r), scope) for r in rs)
            v = joint._release(n, b)
            u = joint._erase(len(rs), i, v)
            return (f"(.release (ss := [{args}]) (v := {_term(v, [i] + scope)}) "
                    f"(u := {_term(u, scope)}) {_entries(n, rs, scope)} "
                    f"{visit(b, [i] + scope)} {_uses(len(rs), i, v, [i] + scope)} (by decide))")
        case ("delay", b):
            return f"(.delay {visit(b)})"
        case ("app", f, a):
            return f"(.app {visit(f)} {visit(a)})"
        case ("let", i, a, b):
            return f"(.app (.lam {visit(b, [i] + scope)}) {visit(a)})"
        case ("fn", i, x, b, a):
            return f"(.app (.lam {visit(a, [i] + scope)}) (.lam {visit(b, [x] + scope)}))"
    raise AssertionError(t)


def _expr(t, scope):
    match t:
        case ("blank",):
            return ".blank"
        case ("v", i):
            return f"(.slot {scope.index(i)})"
        case ("delay", a):
            return f"(.later {_expr(a, scope)})"
        case ("app", f, a):
            return f"(.join {_expr(f, scope)} {_expr(a, scope)})"
        case ("let", i, a, b):
            return f"(.bind {_expr(a, scope)} {_expr(b, [i] + scope)})"
        case ("check", i, j, a):
            return f"(.check {scope.index(i)} {scope.index(j)} {_expr(a, scope)})"
    raise AssertionError(t)


def _origin(t):
    match t:
        case ("v", _):
            return ".slot"
        case ("app", f, _):
            return f"(.join {_origin(f)})"
        case ("let", i, a, b):
            key, j = joint._origin(b)
            if key is not i:
                return f"(.outer {_origin(b)})"
            _, d = joint._origin(a)
            return (f"(.inner (d := {d}) (j := {j}) {_origin(a)} {_origin(b)} "
                    "(by simp [Loose]))")
    raise AssertionError(t)


def _acts(t, x, n):
    head = joint._origin(t)
    if head and head[0] is x and head[1] >= n - 1:
        return f"(.here (k := {head[1]}) {_origin(t)} (by decide))"
    paths = {"v": (), "blank": (), "delay": ((1, "later"),), "app": ((1, "left"), (2, "right")),
             "let": ((2, "arg"), (3, "body")), "check": ((3, "check"),)}
    for i, direction in paths[t[0]]:
        if p := _acts(t[i], x, n):
            return f"(.{direction} {p})"
    return None


def _delay(t, scope, n):
    for _ in range(n - 3):
        t = t[1]
    return f"⟨{_term(t, scope)},rfl⟩"


def _compile(t, e, source, graph, modes, n):
    """Build a constructor proof. A spare in source accounts for the
    extra index of the two-position rule. Graph indices always use names."""
    def rec(u, v, sc=source, gc=graph, s=modes):
        return _compile(u, v, sc, gc, s, n)

    match t:
        case ("v", i):
            return f"(.slot (s := {modes}) (i := {source.index(i)}) rfl)"
        case ("delay", b):
            return f"(.later {rec(b, e[1])})"
        case ("let", i, a, b):
            body = rec(b, e[3], [i] + source, [i] + graph, f"(extend {modes} .value)")
            return f"(.bind {rec(a, e[2])} {body})"
        case ("app", f, a):
            if e[0] == "app":
                return f"(.join {rec(f, e[1])} {rec(a, e[2])})"
            i = source.index(f[1])
            op = f"(s := {modes}) (i := {i})"
            if e[0] == "check":
                out = graph.index(e[2])
                return f"(.use {op} (j := {out}) rfl {rec(a, e[3])} {_delay(a, source, n)})"
            r, d = joint._origin(e[2])
            return (f"(.call {op} (r := {graph.index(r)}) (d := {d}) rfl "
                    f"{rec(a, e[2])} {_origin(e[2])})")
        case ("fn", i, x, b, t):
            if e[2] == ("blank",):
                arg, h, body = e[2], e[3][2], e[3][3]
            else:
                arg, h, body = e[2][2], e[2][3], e[3]
            middle = rec(b, h, [x] + source, [x] + graph, f"(extend {modes} .value)")
            if e[2] == ("blank",):
                right = rec(t, body, [None, i] + source, [i, x] + graph, f"(double {modes})")
                return (f"(.shared (s := {modes}) {middle} {_acts(h, x, n)} {right} "
                        "(by simp only [Absent]; decide))")
            head = f"(s := {modes})"
            r, d = joint._origin(arg)
            j, k = joint._origin(h)
            pos = graph.index(r)
            right = rec(t, body, [i] + source, [i] + graph, f"(extend {modes} (.head {pos} {d}))")
            return (f"(.fn {head} (r := {pos}) (d := {d}) (j := {([x] + graph).index(j)}) (k := {k}) "
                    f"{middle} {_origin(h)} (by simp [Loose]) {right} "
                    "(by simp only [Absent]; decide) (by simp only [Absent]; decide))")
    raise AssertionError(t)


def _header(n, arities, slots, trees, sources, changed):
    scope = list(slots)
    m = len(scope)
    ts = ",\n    ".join(_term(t, scope) for t in sources)
    es = ",\n    ".join(_expr(e, scope) for _, e in trees)
    lengths = [k - 1 for k in arities.values()]
    out = [
        "import FrontierResearch.JointSupplyDerive",
        "open FrontierResearch FrontierResearch.JointSupply",
        "namespace Sample",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 4000000",
        f"def lengths (i : Nat) := ({lengths} : List Nat).getD i 0",
        f"def terms : List Term :=\n  [{ts}]",
        f"def trees : List (Expr {m}) :=\n  [{es}]",
    ]
    if changed:
        out[0] = "import FrontierResearch.JointSupplyShortCertificate"
        us = ",\n    ".join(_term(t, scope) for t, _ in trees)
        out.append(f"def residual : List Term :=\n  [{us}]")
        out.append(f"theorem steps : Short.Entries {n} terms residual :=\n  {_entries(n, sources, scope)}")
    target = "residual" if changed else "terms"
    out.append(f"theorem compiled : Compiled {n-2} {m} {target} trees := by")
    for t, e in trees:
        out.extend(["  apply Compiled.cons", "  · exact " + _compile(t, e, scope, scope, f"(plain {m})", n)])
    return out + ["  exact .nil"]


def _numbered(slots, trees):
    """Reconstruct the order of the Lean forest so each rule can be cited."""
    rules = []
    count = len(slots)

    def visit(t, env):
        nonlocal count
        root = count
        count += 1
        if t == ("blank",):
            return root
        k = len(rules)
        rules.append(None)
        match t:
            case ("v", i):
                rules[k] = ("plain", env[i], root, 0)
            case ("delay", b):
                rules[k] = ("plain", visit(b, env), root, 1)
            case ("app", f, a):
                rules.append(None)
                op = visit(f, env)
                rules[k] = ("result", root, op, 1)
                rules[k + 1] = ("input", visit(a, env), op, 1)
            case ("let", i, a, b):
                arg = visit(a, env)
                rules[k] = ("plain", visit(b, env | {i: arg}), root, 0)
            case ("check", i, j, a):
                rules.append(("plain", env[j], root, 0))
                rules[k] = ("plain", visit(a, env), env[i], 0)
            case _:
                raise AssertionError(t)
        return root

    for _, t in trees:
        visit(t, slots)
    return count, rules


def _heights(count, edges):
    """Independently compute potentials or a list of contradictory equations."""
    links = [[] for _ in range(count)]
    for u, i, v, j, proof in edges:
        links[u].append((v, j - i, proof))
        links[v].append((u, i - j, proof))
    h, paths = {}, {}
    for start in range(count):
        if start in h:
            continue
        h[start], paths[start] = 0, []
        todo = deque([start])
        while todo:
            u = todo.popleft()
            for v, delta, edge in links[u]:
                if v not in h:
                    h[v], paths[v] = h[u] + delta, paths[u] + [edge]
                    todo.append(v)
                elif h[v] != h[u] + delta:
                    cycle = dict.fromkeys(paths[u] + [edge] + paths[v])
                    return None, list(cycle)
    return h, None


def _derive(n, arities, count, rules):
    # A synchronous replay supplies independent justifications for the
    # events in the faster queue. The kernel checks the emitted proof.
    proof = []
    marks = {}
    required = {}
    edges = []
    calls = []

    def mark(u, d, k, term):
        at = marks.setdefault((u, d), {})
        if k not in at:
            name = f"m{len(proof)}"
            proof.append(f"have {name} : (a {u}).hit {d} {k} := {term}")
            at[k] = name

    for i, s in enumerate(arities.values()):
        mark(i, 0, s - 1, f"h.slot {i} (by decide)")
    for idx, (kind, lo, hi, gap) in enumerate(rules):
        edge = f"e{idx}"
        if kind == "plain":
            proof.append(f"have {edge} := Certificate.plain h {idx} {lo} {hi} {gap} (by decide) rfl")
            edges.append((lo, 0, hi, gap, edge))
        elif kind == "result":
            proof.append(f"have {edge} := Certificate.result h {idx} {hi} {lo} rfl")
            edges.append((hi, 1, lo, 0, edge))
        else:
            calls.append((idx, lo, hi))

    active = set()
    while True:
        before = len(proof)
        for idx, arg, op in calls:
            for k, fact in marks.get((op, 0), {}).items():
                if (idx, k) in active:
                    continue
                edge = f"c{idx}_{k}"
                active.add((idx, k))
                proof.append(f"have {edge} := Certificate.input h {idx} {arg} {op} {k} rfl {fact}")
                edges.append((arg, 0, op, k + 1, edge + ".1"))
                required[op, 0] = edge + ".2"

        height, cycle = _heights(count, edges)
        if cycle:
            for i, edge in enumerate(cycle):
                proof.append(f"have q{i} := {edge}.eq")
            return "CYCLE", proof + ["omega"]
        snapshot = [(u, d, k, f) for (u, d), ms in marks.items() for k, f in ms.items()]
        for u, i, v, j, edge in edges:
            for w, d, k, fact in snapshot:
                if w == u and d >= i:
                    mark(v, j + d - i, k, f"{edge}.rel.send {d-i} {k} {fact}")
                if w == v and d >= j + n - 1:
                    mark(u, i + d - j, k, f"{edge}.rel.back {d-j} {k} (by decide) {fact}")
        if before == len(proof):
            break

    while True:
        before = len(required)
        for u, i, v, j, edge in edges:
            for (w, d), ms in marks.items():
                if w != u or d < i:
                    continue
                left, right = (u, d), (v, j + d - i)
                if right not in marks or (left in required) == (right in required):
                    continue
                k = min(ms)
                link = f"({edge}.rel.keep {d-i} {k} {ms[k]})"
                if left in required:
                    target, term = right, f"{link}.mp {required[left]}"
                else:
                    target, term = left, f"{link}.mpr {required[right]}"
                name = f"l{len(proof)}"
                proof.append(f"have {name} : (a {target[0]}).long {target[1]} := {term}")
                required[target] = name
        if before == len(required):
            break

    for (u, d), fact in required.items():
        ms = marks[u, d]
        if len(ms) > 1:
            k, j = sorted(ms)[:2]
            proof.append(f"exact Certificate.mismatch h {u} {d} {k} {j} (by decide) {ms[k]} {ms[j]} {fact}")
            return "CONFLICT", proof

    # Any common additive constant giving room for all forced marks works.
    shift = max([1 - min(height.values(), default=0)] +
                [d + max(ms) + 1 - height[u] for (u, d), ms in marks.items()])
    rows = []
    for u in range(count):
        hits = sorted((d, k) for (v, d), ms in marks.items() if u == v for k in ms)
        long = sorted(d for v, d in required if u == v)
        rows.append(f"⟨{shift + height[u]}, {hits}, {long}⟩")
    return "ACCEPT", ["refine ⟨_, Certificate.verified (rows := [",
                      "  " + ",\n    ".join(rows) + "]) ?_⟩", "rfl"]


def certificate(order, arities, entries):
    verdict = joint.check(order, arities, entries)
    slots, sources = joint._sources(order, arities, entries)
    slots, trees = joint._elaborate(order, slots, sources)
    changed = any(t != u for t, (u, _) in zip(sources, trees, strict=True))
    check, proof = _derive(order, arities, *_numbered(slots, trees))
    if check != verdict:
        raise RuntimeError("Disagreement between the work queue and certificate generator")
    out = _header(order, arities, slots, trees, sources, changed)
    ans = "true" if verdict == "ACCEPT" else "false"
    out.append(f"theorem verdict : Contact.Local.decideTerm {order} "
               f"(original {len(slots)} lengths terms) = {ans} := by")
    if ans == "false":
        out.extend(["  apply Bool.eq_false_iff.mpr", "  unfold Ne"])
    theorem = "Short.answer" if changed else "Certificate.answer"
    evidence = "steps compiled" if changed else "compiled"
    out.append(f"  rw [{theorem} (n := {order}) (r := lengths) {evidence} (by decide) "
               "(Certificate.arities rfl)]")
    if ans == "false":
        out.append("  rintro ⟨a,h⟩")
    out.extend(f"  {line}" for line in proof)
    out.extend(["#print axioms verdict", "end Sample", ""])
    return "\n".join(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("arities", type=json.loads)
    parser.add_argument("entries", type=json.loads)
    args = parser.parse_args()
    try:
        print(certificate(args.order, args.arities, args.entries), end="")
    except ValueError as error:
        parser.error(str(error))
