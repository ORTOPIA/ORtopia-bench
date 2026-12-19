"""Control submissions for real arithmetic in the drone-delivery model."""
import json
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evaluation/meaning_pilot"))
import judge
from whole.submit_drone_profit import drone_sample


def grade(doc):
    return judge.evaluate_strict("P0039", json.dumps(doc, ensure_ascii=False).encode(), os.environ["LEAN_BIN"])


class DroneProfitTests(unittest.TestCase):
    def test_reordered_rows(self):
        doc = drone_sample()
        doc["symbols"].reverse()
        doc["formulas"].reverse()
        result = grade(doc)
        self.assertEqual((result["strict_result"], result["whole"]), ("correct", "equivalent"), result)
        self.assertGreater(result["arithmetic_domain"]["sqrt_obligations"], 0)

    def test_omitted_network_cost(self):
        doc = drone_sample()
        obj = doc["formulas"][-1]
        obj["expr"] = obj["expr"][1]
        result = grade(doc)
        self.assertEqual(result["source_formulas"]["objective"]["status"], "different", result)
        self.assertEqual(result["whole"], "different", result)

    def test_negative_radicand(self):
        doc = drone_sample()
        obj = doc["formulas"][-1]
        obj["expr"] = ["add", obj["expr"], ["sqrt", ["rat", -1, 1]]]
        result = grade(doc)
        self.assertEqual(result["strict_result"], "unknown", result)
        self.assertIn(obj["id"], result["arithmetic_domain"]["unproved_formula_ids"])


if __name__ == "__main__":
    unittest.main()
