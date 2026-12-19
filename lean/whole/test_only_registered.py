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


class RegisteredWholeOnlyTests(unittest.TestCase):
    def score(self, pid, doc):
        with patch.object(submit, "row_pairs", side_effect=AssertionError("row matcher called")), \
             patch.object(submit.judge.pairing, "plan", side_effect=AssertionError("row pairing called")), \
             patch.object(submit.judge.audit, "check", side_effect=AssertionError("row audit called")), \
             patch.object(submit.proofs, "row_find", side_effect=AssertionError("row theorem generated")):
            receipt = only_registered.evaluate(pid, encode(doc), os.environ["LEAN_BIN"])
        self.assertEqual(receipt["mode"], "whole-only")
        self.assertEqual(receipt["stage"], "lean")
        self.assertNotIn("source_formulas", receipt)
        self.assertNotIn("formulas", receipt["mapping"])
        return receipt["whole"], receipt["strict_result"]

    def test_bin_assignment(self):
        doc = json.loads((LEAN_ROOT / "evaluation/meaning_pilot/controls/P0029.json").read_bytes())
        assignment = next(row for row in doc["formulas"] if row["id"] == "R14")
        merge_constraints(doc)
        # A domain predicate can be repeated among feasibility constraints on
        # admissible inputs without excluding any observable plan.
        input_fact = next(row["expr"] for row in doc["formulas"] if row["kind"] == "input")
        doc["formulas"][-1]["expr"].append(input_fact)
        self.assertEqual(self.score("P0029", doc), ("equivalent", "correct"))
        doc["formulas"][-1]["expr"].remove(assignment["expr"])
        self.assertEqual(self.score("P0029", doc), ("different", "not-passed"))

    def test_dispatch(self):
        doc = sample()
        # Split both inequalities of one bound before regrouping the others.
        first, *rest = doc["formulas"]
        left, right = first["expr"][1:]
        doc["formulas"] = rest
        merge_constraints(doc)
        doc["formulas"] += [dict(first, id="lower", expr=left), dict(first, id="upper", expr=right)]
        self.assertEqual(self.score("P0210", doc), ("equivalent", "correct"))
        next(row for row in doc["formulas"] if row["kind"] == "objective")["expr"] = 0
        self.assertEqual(self.score("P0210", doc), ("different", "not-passed"))


if __name__ == "__main__":
    unittest.main()
