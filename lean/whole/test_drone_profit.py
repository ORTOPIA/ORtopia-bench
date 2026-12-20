"""Control submissions for real arithmetic in the drone-delivery model."""
import json
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_drone_profit import drone_sample
from whole.test_only_registered import assert_graph


def grade(doc):
    return judge.evaluate_strict("P0039", json.dumps(doc, ensure_ascii=False).encode(), os.environ["LEAN_BIN"])


class DroneProfitTests(unittest.TestCase):
    def test_reordered_rows(self):
        doc = drone_sample()
        doc["symbols"].reverse()
        doc["formulas"].reverse()
        result = grade(doc)
        assert_graph(self, result, "equivalent")
        # Four distinct square-root guards and three nonzero denominator guards.
        self.assertEqual(result["arithmetic_domain"]["status"], "proved")
        self.assertEqual(result["arithmetic_domain"]["checks"], 7)

    def test_omitted_network_cost(self):
        doc = drone_sample()
        obj = doc["formulas"][-1]
        obj["expr"] = obj["expr"][1]
        result = grade(doc)
        assert_graph(self, result, "different")

    def test_negative_radicand(self):
        doc = drone_sample()
        obj = doc["formulas"][-1]
        obj["expr"] = ["add", obj["expr"], ["sqrt", ["rat", -1, 1]]]
        result = grade(doc)
        assert_graph(self, result, "unknown")
        self.assertEqual(result["arithmetic_domain"]["status"], "unknown", result)


if __name__ == "__main__":
    unittest.main()
