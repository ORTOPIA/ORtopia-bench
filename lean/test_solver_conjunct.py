"""Conjunct markers must not inject syntax into a Lean proof."""
import unittest

from whole.solver_conjunct import projection


class ProjectionTests(unittest.TestCase):
    def test_nested(self):
        group = "((A ∧ B) ∧ (C ∧ (D ∧ E)) ∧ F)"
        self.assertEqual(projection(group, "B"), ".1")
        self.assertEqual(projection(group, "E"), ".2.1")
        self.assertEqual(projection(group, "F"), ".2.2")
        self.assertEqual(projection("(A)", "A"), "")
        self.assertIsNone(projection(group, "G"))

    def test_invalid(self):
        self.assertIsNone(projection(")(A ∧ B)", "B"))
        self.assertIsNone(projection("((A ∧ B)", "A"))
        self.assertEqual(projection("((A) ∧ (B #exit))", "B"), ".2")


if __name__ == "__main__":
    unittest.main()
