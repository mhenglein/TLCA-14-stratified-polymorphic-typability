"""Regression and falsification tests for the joint input comparisons."""

import itertools
import unittest
from unittest.mock import patch

from scripts import joint_supply as joint
from scripts import joint_supply_certificate as certify
from scripts import mixed


def hold(t, d):
    for _ in range(d):
        t = [t]
    return t


def walk(t, a, d):
    for _ in range(d):
        t = [t, a]
    return t


def trial(j, d, probe=True, body=None):
    if body is None:
        body = walk("x", "Y", j)
    t = ["fn", "f", "x", body, ["let", "_", ["f", hold("X", d)], ["f", hold("Z", d)]]]
    return [t, ["X", "Y"]] if probe else [t]


def sharp(d):
    n = d + 4
    body = ["let", "_", walk([walk("x", "w", d), hold("w", n + 1)], "w", 2), "x"]
    receiver = ["let", "_", ["f", hold("X", d)], [walk(["f", hold("z", d + n)], "w", d), "v"]]
    return dict(X=n, z=n + 1, w=n, v=n), [["fn", "f", "x", body, receiver], ["z", "w"]]


def rounds(n, slots, graph):
    # Reuse the slower synchronous algorithm with the same graph as input.
    count, links, calls = graph
    with patch.object(mixed, "comparisons", return_value=(count, set(links), calls)):
        return mixed.check(n, slots, [])


class JointSupplyTests(unittest.TestCase):
    def verify(self, n, slots, entries, expected):
        graph = joint.comparisons(n, slots, entries)
        self.assertEqual(joint._solve(n, slots, *graph), expected, (n, slots, entries))
        self.assertEqual(rounds(n, slots, graph), expected, (n, slots, entries))

    def test_inclusion(self):
        base = ["x", "z"]
        terms = base + [[t] for t in base] + [[u, v] for u in base for v in base]
        for n in (2, 3, 4):
            for a, b in itertools.product((n, n + 1), repeat=2):
                slots = dict(x=a, z=b)
                for f, t in itertools.product(terms, repeat=2):
                    for entries in ([f, t], [[f, t]]):
                        self.assertEqual(joint.check(n, slots, entries), mixed.check(n, slots, entries))

    def test_c119(self):
        for n in range(2, 6):
            for c, a, b, e in itertools.product(range(n, n + 2), repeat=4):
                slots = dict(r=c, x=a, z=b, y=e)
                pair = [["r", "x"], ["r", "z"]]
                self.verify(n, slots, pair, "ACCEPT")
                self.verify(n, slots, [["x", "y"]] + pair, "ACCEPT" if a == b else "CONFLICT")

    def test_arity_criterion(self):
        # JointSupply.conflict, conflictExtra and separate. At d = j the
        # probe makes a balanced graph fail exactly at unequal arities.
        for n in range(2, 8):
            j = n - 1
            for a, b, c in itertools.product(range(n, n + 2), repeat=3):
                slots = dict(X=a, Z=b, Y=c)
                self.verify(n, slots, trial(j, j - 1, False), "ACCEPT" if a == b else "CYCLE")
                self.verify(n, slots, trial(j, j), "ACCEPT" if a == b else "CONFLICT")
                self.verify(n, slots, trial(j, j, False), "ACCEPT")
                copies = [["let", "x", hold(i, j), walk("x", "Y", j)] for i in ("X", "Z")]
                self.verify(n, slots, [*copies, ["X", "Y"]], "ACCEPT")

    def test_path_through_local_binding(self):
        for n in range(3, 7):
            body = ["let", "u", ["x", "Y"], walk("u", "Y", n - 2)]
            for b in (n, n + 1):
                slots = dict(X=n, Z=b, Y=n)
                entries = trial(n - 1, n - 3, False, body)
                self.verify(n, slots, entries, "ACCEPT" if b == n else "CYCLE")

    def test_no_adding_independent_uses(self):
        body = ["let", "_", ["x", "Y"], ["x", "Y"]]
        with self.assertRaises(ValueError):
            joint.check(3, dict(X=3, Z=4, Y=3), trial(2, 0, False, body))

    def test_delay_boundary(self):
        for d in range(5):
            slots, entries = sharp(d)
            n = d + 4
            # Sharp.sharp proves the source passes at n. Forcing the same
            # graph one order higher gives a spurious conflict.
            graph = joint.comparisons(n - 1, slots, entries)
            self.assertEqual(joint._solve(n, slots, *graph), "CONFLICT")
            self.assertEqual(rounds(n, slots, graph), "CONFLICT")
            with self.assertRaises(ValueError):
                joint.check(n, slots, entries)

    def test_path_boundary(self):
        for j in range(6):
            slots = dict(X=j + 2, Z=j + 3, Y=j + 2)
            with self.assertRaises(ValueError):
                joint.check(j + 2, slots, trial(j, j))
            if j:
                graph = joint.comparisons(j + 1, slots, trial(j, j))
                self.assertEqual(joint._solve(j + 2, slots, *graph), "CONFLICT")

    def test_same_origin_self_application(self):
        for n in range(2, 6):
            for b in (n, n + 1):
                body = ["let", "_", ["f", ["r", "z"]], walk(["f", ["r", "x"]], "y", n - 1)]
                t = ["fn", "f", "q", ["q", "q"], body]
                self.verify(n, dict(r=n, x=n, z=b, y=n), [t], "ACCEPT" if b == n else "CYCLE")

    def test_value_binding_conflict(self):
        for n in range(2, 6):
            v = hold("r", n)
            t = ["let", "u", v, ["let", "_", ["c", "u"], ["d", "u"]]]
            rest = [["c", hold("x", n - 1)], ["d", hold("z", n - 1)], ["x", "y"]]
            for b in (n, n + 1):
                slots = dict(c=n, d=n, x=n, z=b, r=n, y=n)
                self.verify(n, slots, [t, *rest], "ACCEPT" if b == n else "CONFLICT")
                self.verify(n, slots, [["c", v], ["d", v], *rest], "ACCEPT")

    def test_no_liftable_head_call(self):
        for n in (2, 3, 4):
            for b in (n, n + 1):
                # Both arguments use the new local variable u. In each
                # scope the origin is r at depth one.
                right = ["let", "u", "x", walk(["f", ["r", "u"]], "y", n - 1)]
                left = ["let", "u", "z", ["f", ["r", "u"]]]
                receiver = ["let", "_", left, right]
                term = ["fn", "f", "q", ["q", "q"], receiver]
                self.verify(n, dict(r=n, x=n, y=n, z=b), [term], "ACCEPT" if b == n else "CYCLE")
        nested = ["fn", "f", "q", "q", ["fn", "g", "p", "p", ["g", ["f", "x"]]]]
        self.verify(3, {"x": 3}, [nested], "ACCEPT")

    def test_lexical_scope(self):
        slots = dict(x=2, y=2)
        self.verify(2, slots, [["let", "u", ["x", "x"], "y"]], "CYCLE")
        self.verify(2, slots, [["let", "x", "y", ["x", "x"]]], "CYCLE")
        self.verify(2, slots, [["let", "x", "y", "x"]], "ACCEPT")
        self.verify(2, slots, [["fn", "f", "f", "f", ["f", "x"]]], "ACCEPT")
        # The demand rule permits every argument to depend on local values.
        receiver = ["let", "u", "x", ["let", "_", ["f", "u"], ["f", "x"]]]
        self.verify(2, slots, [["fn", "f", "z", ["z", "y"], receiver]], "ACCEPT")
        # A nested result loses one arrow. Adding a delay restores it.
        inner = ["f", ["x"]]
        self.verify(2, slots, [["fn", "f", "z", ["z", "y"], ["f", inner]]], "CYCLE")
        self.verify(2, slots, [["fn", "f", "z", ["z", "y"], ["f", [inner]]]], "ACCEPT")
        local = ["fn", "f", "z", ["z", "y"], ["let", "u", "x", ["f", "u"]]]
        self.verify(2, slots, [local], "ACCEPT")
        shadow = ["fn", "f", "z", ["z", "y"], ["let", "x", "y", ["f", "x"]]]
        self.verify(2, slots, [shadow], "CYCLE")
        unused = ["fn", "f", "z", ["z", "y"], "x"]
        with self.assertRaises(ValueError):
            joint.check(2, slots, [unused])

    def test_certificate_generation(self):
        # Text and verdict regression only. Lean replay is separate.
        for n in range(2, 6):
            for b in (n, n+1):
                for entries in (trial(n-1, n-1), trial(n-1, n-2, False)):
                    slots = dict(X=n, Y=n, Z=b)
                    proof = certify.certificate(n, slots, entries)
                    answer = "true" if b == n else "false"
                    self.assertIn(f"(original 3 lengths terms) = {answer}", proof)
                    self.assertIn("Certificate.answer", proof)

    def test_short_paths(self):
        # For j=n-2 the literal common-input comparison gives a false
        # negative. The new contextual step retains the two separate results.
        for n in range(2, 8):
            j = n - 2
            slots = dict(X=n, Z=n+1, Y=n)
            a, b = ["f", hold("X", j)], ["f", hold("Z", j)]
            receiver = ["let", "_", a, b]
            t = ["short", "f", ["Y"] * j, receiver]
            self.verify(n, slots, [t, ["X", "Y"]], "ACCEPT")
            proof = certify.certificate(n, slots, [t, ["X", "Y"]])
            self.assertIn("Short.Entries", proof)
            self.assertIn("Short.answer", proof)
            t = ["short", "f", ["Y"] * (j+1),
                 ["let", "_", ["f", hold("X", j+1)], ["f", hold("Z", j+1)]]]
            with self.assertRaises(ValueError):
                joint.check(n, slots, [t])

    def test_all_lengths(self):
        # Outer arities need only reach n, even for longer paths.
        for n in range(2, 7):
            for j in range(2*n+2):
                for b in (n, n + 1):
                    slots = dict(X=n, Z=b, Y=n)
                    ts = trial(j, j)
                    if j+2 <= n:
                        ts[0] = ["short", "f", ["Y"] * j, ts[0][-1]]
                    ans = "ACCEPT" if j+2 <= n or n == b else "CONFLICT"
                    self.verify(n, slots, ts, ans)

    def test_short_retain(self):
        s = dict(X=4, Z=5, Y=4, W=4)
        side = [["X", "Y"], ["Z", "W"]]
        t = ["short", "f", side, ["f", [["X"]]]]
        self.verify(4, s, [t], "ACCEPT")
        t[2][1] = ["X", "X"]
        self.verify(4, s, [t], "CYCLE")
        t[3] = "Y"
        self.verify(4, s, [t], "CYCLE")
        self.verify(4, s, [["short", "f", [], "X"]], "ACCEPT")
        self.verify(4, s, [["short", "f", [], ["f", ["f", "X"]]]], "ACCEPT")
        for j in (1, 2):
            with self.assertRaises(ValueError):
                joint.check(4, s, [["short", "f", ["X"] * j, ["f", hold("X", j-1)]]])

    def test_short_scope(self):
        s = dict(X=3, Z=4, Y=3)
        for t in (["short", "f", ["Y"], ["let", "f", "X", "f"]],
                  ["short", "f", ["Y"], ["short", "g", [], ["f", [["g", "X"]]]]],
                  ["let", "Y", "Z", ["short", "f", ["Y"], ["f", ["Y"]]]]):
            self.verify(3, s, [t], "ACCEPT")
        for t in (["short", "f", [], "f"], ["short", "f", [], ["f", "f"]],
                  ["short", "f", ["f"], "Y"], ["short", "f", "Y", "X"],
                  ["short", "f", ["X"], ["short", "g", [], ["g", "f"]]]):
            with self.assertRaises(ValueError):
                joint.check(3, s, [t])

    def test_bad_inputs(self):
        for args in [(1, {}, []), (2, {"v": 1}, []), (2, {"v": 2.0}, []),
                     (2, {}, ["x"]), (2, {}, "x"), (2, {}, [[]]), (2, [], []),
                     (True, {}, []), (2, {}, [["let", "x", "x", "x"]]),
                     (2, {"x": 2}, [["fn", "f", "a", "a", "f"]]),
                     (2, {"x": 2}, [["fn", "f", "a", "a", ["f", "f"]]])]:
            with self.assertRaises(ValueError):
                joint.check(*args)
        self.verify(2, {}, [], "ACCEPT")
        self.verify(2, {"v": 2}, [], "ACCEPT")
