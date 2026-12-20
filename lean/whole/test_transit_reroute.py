"""End-to-end controls for P0077's formula-and-meaning submissions."""
import json
import os
import unittest
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_transit_reroute import reroute_sample
from whole.test_only_registered import assert_graph


def grade(doc):
    return judge.evaluate_strict("P0077", json.dumps(doc,ensure_ascii=False).encode(), os.environ["LEAN_BIN"])


class TransitRerouteTests(unittest.TestCase):
    def test_reordered_constraints(self):
        doc = reroute_sample()
        doc["formulas"].reverse()
        result = grade(doc)
        assert_graph(self, result, "equivalent")
        self.assertEqual(result["arithmetic_domain"]["status"], "proved")
        self.assertEqual(result["arithmetic_domain"]["checks"], 1)

    def test_missing_reference_cost(self):
        doc = reroute_sample()
        objective = doc["formulas"][-1]
        self.assertEqual(objective["expr"][2],["at","reference"])
        objective["expr"] = objective["expr"][1]
        result = grade(doc)
        assert_graph(self, result, "different")

if __name__ == "__main__":
    unittest.main()
