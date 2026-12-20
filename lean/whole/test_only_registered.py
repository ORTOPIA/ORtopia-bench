"""Whole-only scoring accepts regrouped constraints and refutes semantic changes."""
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

LEAN_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(LEAN_ROOT))
from whole import only_registered, submit
from whole.submit_example import sample


def encode(doc):
    return json.dumps(doc, ensure_ascii=False).encode()


def merge_constraints(doc):
    rows = doc["formulas"]
    constraints = [row for row in rows if row["kind"] == "constraint"]
    merged = dict(constraints[0], expr=["and", *(row["expr"] for row in reversed(constraints))],
                  meaning="All operating constraints taken together")
    doc["formulas"] = [row for row in rows if row["kind"] != "constraint"] + [merged]


def assert_graph(case, receipt, expected):
    """Require a whole-plan verdict and the evidence for that verdict."""
    score = {"equivalent": "correct", "different": "not-passed", "unknown": "unknown"}
    case.assertEqual(receipt["stage"], "lean", receipt)
    case.assertEqual(receipt["mode"], "whole-only")
    case.assertEqual((receipt["whole"], receipt["strict_result"]), (expected, score[expected]), receipt)
    proof = receipt["lean"]["reformulation"]
    case.assertEqual(proof["criterion"], "PlanGraph.Equivalent")
    case.assertEqual(proof["input_policy"], "reference-only")
    case.assertEqual(proof["whole"], expected)
    obligations = ["sense", "forward", "backward"] if expected == "equivalent" else []
    case.assertEqual(proof["certified_obligations"], obligations)
    case.assertNotIn("formulas", receipt["mapping"])
    case.assertNotIn("source_formulas", receipt)
    case.assertNotIn("input_conditions", receipt)
    if receipt.get("arithmetic_domain", {}).get("status") == "unknown":
        case.assertEqual(expected, "unknown")
        case.assertNotIn("judge_sha256", receipt)
    else:
        case.assertRegex(receipt.get("judge_sha256", ""), r"^[0-9a-f]{64}$")
        case.assertRegex(receipt.get("judge_log_sha256", ""), r"^[0-9a-f]{64}$")


class RegisteredWholeOnlyTests(unittest.TestCase):
    def score(self, pid, doc):
        with patch.object(submit, "row_pairs", side_effect=AssertionError("row matcher called")), \
             patch.object(submit.judge.pairing, "plan", side_effect=AssertionError("row pairing called")), \
             patch.object(submit.judge.audit, "check", side_effect=AssertionError("row audit called")), \
             patch.object(submit.proofs, "row_find", side_effect=AssertionError("row theorem generated")):
            receipt = only_registered.evaluate(pid, encode(doc), os.environ["LEAN_BIN"])
        return receipt

    def test_bin_assignment(self):
        doc = json.loads((LEAN_ROOT / "evaluation/meaning_pilot/controls/P0029.json").read_bytes())
        assignment = next(row for row in doc["formulas"] if row["id"] == "R14")
        merge_constraints(doc)
        # A domain predicate can be repeated among feasibility constraints on
        # admissible inputs without excluding any observable plan.
        input_fact = next(row["expr"] for row in doc["formulas"] if row["kind"] == "input")
        doc["formulas"][-1]["expr"].append(input_fact)
        assert_graph(self, self.score("P0029", doc), "equivalent")
        doc["formulas"][-1]["expr"].remove(assignment["expr"])
        assert_graph(self, self.score("P0029", doc), "different")

    def test_inconsistent_input_cannot_hide_sense(self):
        doc = json.loads((LEAN_ROOT / "evaluation/meaning_pilot/controls/P0433.json").read_bytes())
        precheck = next(row for row in doc["formulas"] if row["kind"] == "input")
        precheck["expr"] = ["eq", 0, 1]
        assert_graph(self, self.score("P0433", doc), "equivalent")
        self.assertEqual(doc["sense"], "min")
        doc["sense"] = "max"
        assert_graph(self, self.score("P0433", doc), "different")

    def test_dispatch(self):
        doc = sample()
        # Split both inequalities of one bound before regrouping the others.
        first, *rest = doc["formulas"]
        left, right = first["expr"][1:]
        doc["formulas"] = rest
        merge_constraints(doc)
        doc["formulas"] += [dict(first, id="lower", expr=left), dict(first, id="upper", expr=right)]
        assert_graph(self, self.score("P0210", doc), "equivalent")
        next(row for row in doc["formulas"] if row["kind"] == "objective")["expr"] = 0
        assert_graph(self, self.score("P0210", doc), "different")


if __name__ == "__main__":
    unittest.main()
