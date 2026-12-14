"""Regression checks for the two closures, including an independent graph test."""

import itertools
import unittest

from scripts.mixed import check
from scripts.positions import accepts


class MixedTests(unittest.TestCase):
    def test_well_formed(self):
        for args in [(1, {}, []), (2, {"x": 1}, []), (2, {"x": 2.0}, []),
                     (2, {}, ["x"]), (2, {}, "x"), (2, {}, [[]]), (2, [], [])]:
            with self.assertRaises(ValueError):
                check(*args)

    def test_triple(self):
        pair = [["r", "x"], ["r", "z"]]
        for n in range(2, 6):
            for c, a, b, e in itertools.product(range(n, n + 3), repeat=4):
                slots = {"r": c, "x": a, "z": b, "y": e}
                self.assertEqual(check(n, slots, pair), "ACCEPT")
                outcome = "ACCEPT" if a == b else "CONFLICT"
                self.assertEqual(check(n, slots, [["x", "y"]] + pair), outcome)
                self.assertEqual(check(n, dict(reversed(list(slots.items()))),
                                       pair[::-1] + [["x", "y"]]), outcome)

    def test_empty_and_unused(self):
        self.assertEqual(check(2, {}, []), "ACCEPT")
        self.assertEqual(check(2, {"x": 7}, []), "ACCEPT")
        self.assertEqual(check(2, {"x": 2, "y": 4}, [[["x"], "y"]]), "ACCEPT")
        self.assertEqual(check(2, {"x": 2, "y": 4}, [["x", "x"]]), "CYCLE")

    def test_projection_lists(self):
        # Earlier theorem and a separate queue-based computation.
        base = ["x", "y"]
        more = base + [[v] for v in base] + [[u, v] for u in base for v in base]
        for n in (2, 3, 4):
            for s in (n, n + 1):
                for f, a in itertools.product(more, repeat=2):
                    for entries in ([[f, a]], [f, a], [["r", f], ["r", a], ["x", "y"]]):
                        self.assertEqual(check(n, dict.fromkeys("xyr", s), entries) == "ACCEPT",
                                         accepts(n, s, entries), (n, s, entries))

    def test_returned_and_late(self):
        slots = dict.fromkeys("prxy", 2)
        bad = [[[["p", "r"], "x"], "y"], [[["r", ["x"]], "x"], "y"]]
        self.assertEqual(check(2, slots, bad), "CYCLE")
        slots["x"] = 3
        self.assertEqual(check(2, slots, bad), "CYCLE")
        self.assertEqual(check(2, slots, [["r", "x"], ["r", "y"]]), "ACCEPT")
