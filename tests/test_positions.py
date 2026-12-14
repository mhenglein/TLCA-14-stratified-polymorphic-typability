"""Independent established answers for the direct position illustration."""

import unittest

from scripts.positions import accepts


def call(f, *args):
    for a in args:
        f = [f, a]
    return f


def later(t, k):
    for _ in range(k):
        t = [t]
    return t


class PositionTests(unittest.TestCase):
    def test_well_formed(self):
        for n, s, terms in [(1, 2, []), (2, 0, []), (2, 1, [[]]), (2, 1, [3]),
                            (2, 2, "x"), (2, 2, [["x", "y", "z"]])]:
            with self.assertRaises(ValueError):
                accepts(n, s, terms)

    def test_unused_parameter(self):
        self.assertTrue(accepts(2, 2, [["r", "x"], ["r", "y"], [["x"], "y"]]))

    def test_boundaries(self):
        for n in range(2, 9):
            for s in range(1, 9):
                self.assertTrue(accepts(n, s, []))
                self.assertTrue(accepts(n, s, ["x", "x"]))
                self.assertEqual(accepts(n, s, [["x", "x"]]), n > s)

    def test_late_call(self):
        # C107 and the positive missing-pair case of C108.
        for n in range(2, 9):
            for s in range(1, 9):
                for q in range(1, 9):
                    headers = [["r", later(str(i), i)] for i in range(q + 1)]
                    front = call("0", *(later("z", q - i) for i in range(q)))
                    self.assertTrue(accepts(n, s, [[front, "z"]]))
                    self.assertTrue(accepts(n, s, [[front, "z"]] + headers))
                    self.assertEqual(accepts(n, s, [[front, str(q)]] + headers),
                                     n > min(s, q + 1), (n, s, q))

    def test_computed_operator(self):
        # C108, where the earlier test misses an exposed occurrence.
        for n in range(2, 9):
            for s in range(2, 9):
                xs = ["x"] * (s - 1)
                terms = [call("p", "r", *xs, "y"), call("r", ["x"], *xs, "y")]
                self.assertEqual(accepts(n, s, terms), n > s, (n, s))

    def test_first_failure(self):
        # C105. Delay d is strictly less than s.
        for n in range(2, 9):
            for s in range(1, 9):
                for d in range(s):
                    terms = [["r", "y"], ["r", later("x", d)], call("y", "z", *(["x"] * d))]
                    self.assertEqual(accepts(n, s, terms), n > d + 1, (n, s, d))
