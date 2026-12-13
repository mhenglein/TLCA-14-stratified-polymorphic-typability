import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from order_two import D, I, LISTS, failure, search


class WalkTests(unittest.TestCase):
    def test_all_nine_lists(self):
        self.assertEqual(9, len(set(LISTS)))
        self.assertEqual({(("UL",), ("R",)), (("UR",), ("L",))},
                         {s for s in LISTS if len(s) == 2})
        for entry in (p for s in LISTS for p in s):
            self.assertTrue(all(len(w.replace("U", "")) <= 1 for w in entry))

    def test_matched_child_clash(self):
        edges = [(1, "LR", (2, 3)), (4, "LR", (5, 6)),
                 (2, ("ref", 0), ()), (5, ("dot", 1), ())]
        self.assertIsNone(failure(edges, [], []))
        self.assertEqual("clash", failure(edges, [(1, 4)], []))

    def test_cycle_needs_tie(self):
        edges = [(1, "LR", (2, 3)), (4, "U", (1,))]
        self.assertIsNone(failure(edges, [], []))
        self.assertEqual("cycle", failure(edges, [(3, 4)], []))

    def test_scope_advances_only_at_unary_edges(self):
        edges = [(0, "U", (1,)), (1, "LR", (2, 3)), (3, ("ref", 0), ())]
        self.assertIsNone(failure(edges, [], [(0, "scope", 0)]))
        self.assertEqual("escape", failure(edges, [], [(1, "scope", 0)]))

    def test_ban_under_quantifier(self):
        edges = [(0, "U", (1,)), (1, ("dot", 7), ())]
        self.assertIsNone(failure(edges, [], [(0, "ban", 6)]))
        self.assertEqual("colour", failure(edges, [], [(0, "ban", 7)]))

    def test_unmarked_redex(self):
        witness, _ = search((I, I))
        self.assertIsNotNone(witness)
        self.assertFalse(any(any(c) for c in witness.values()))

    def test_open_shared_slot(self):
        self.assertIsNotNone(search((1, 1))[0])
        self.assertIsNotNone(search(((1, 1),))[0])

    def test_shared_identity(self):
        witness, _ = search((D, I))
        self.assertEqual(((("L", "R"),), ()), witness["A"])
        self.assertEqual(((), (("L", "R"),)), witness["FBF"])


if __name__ == "__main__":
    unittest.main()
