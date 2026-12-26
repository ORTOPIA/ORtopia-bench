"""R30 catalog integrity, proof scope and independent JSON reformulations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import unittest
from unittest.mock import patch

import evaluate
from unified import adapt30, direct30, fixed_transfer, pipeline, separate30, typed30

LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")
ROOT = Path(__file__).resolve().parent
EXAMPLES = ROOT / "whole/examples"


def batch_size(minimum):
    doc = json.loads((EXAMPLES / "P0500.json").read_bytes())
    # Replace 1/(arrival * volume) <= interval by the product comparison.
    row = doc["formulas"][6]
    expr = row["expr"][3][3][3]
    assert expr[0] == "le" and expr[1][0] == "divTotal"
    expr[:] = ["le", ["as", "Real", minimum], ["mul", expr[1][2], expr[2]]]
    row["meaning"] = f"每区每批至少到达{minimum}人，保留密度、间隔和半径边界"
    return json.dumps(doc, ensure_ascii=False).encode()


def deadline(offset):
    doc = json.loads((EXAMPLES / "P0503.json").read_bytes())
    gate = doc["formulas"][2]["expr"][-1][-1][-1]
    gate[1] = [
        "le",
        ["add", ["cast", "Real", gate[1][1]], ["divTotal", ["as", "Real", offset], 4]],
        ["add", ["cast", "Real", gate[1][2]], ["divTotal", ["as", "Real", 1], 2]],
    ]
    row = doc["formulas"][3]["expr"][-1][-1][-1][-1]
    value = row[1][1]
    assert row[0] == "and" and row[1][2][0] == "max"
    a, b = row[1][2][1:]
    row[1] = ["and", ["le", a, value], ["le", b, value]]
    return json.dumps(doc, ensure_ascii=False).encode()


class AdaptationTests(unittest.TestCase):
    def test_group_partition(self):
        groups = {(p, x["round"]) for p, items in fixed_transfer.routes().items() for x in items}
        multi = {(p, r) for p, items in direct30.routes().items() for r in items}
        single = set(adapt30.plans())
        self.assertEqual((len(groups), len(single), len(multi)), (183, 169, 14))
        self.assertFalse(multi & single)
        self.assertEqual(groups, single | multi)
        self.assertEqual(len(set(p for p, r in groups)), 69)
        cap = pipeline.capabilities()
        self.assertEqual(cap["derived_source_targets"], 1611)
        self.assertEqual(cap["operation_generalizations"], 75)
        self.assertEqual(cap["projected_rules"], 2130)
        self.assertFalse(cap["fixed_lemmas_are_submission_verdicts"])

    def test_audits_and_qualified_names(self):
        self.assertEqual(len(adapt30.catalog()), 62)
        for pid, rd in adapt30.plans():
            rows = adapt30.catalog()[pid][rd]
            src, names = adapt30.instructions(pid, rd, rows)
            self.assertEqual(len(names), len(set(names)))
            self.assertTrue(
                all(x["lemma"].startswith(adapt30._module(pid, rd) + "Proof.") for x in rows)
            )
            self.assertIn("#print axioms AuditBundle30", src)
            self.assertEqual(src.count("seal_rules AuditBundle30 using "), 1)
            self.assertEqual(len(rows), len(adapt30.plans()[pid, rd][1]))
        self.assertEqual(
            adapt30.audit_usage("R30USED goal Rule30x0\n", "goal", ["Rule30x0"]), ["Rule30x0"]
        )
        for bad in ["", "R30USED goal other\n", "R30USED goal \nR30USED goal \n"]:
            with self.assertRaises(ValueError):
                adapt30.audit_usage(bad, "goal", ["Rule30x0"])

    def test_both_reformulations_are_accepted_syntax(self):
        for pid, forms in [
            ("P0500", [batch_size(1), batch_size(2)]),
            ("P0503", [deadline(1), deadline(3)]),
        ]:
            for data in forms:
                result = evaluate.judge.validate_submission(pid, data)
                self.assertEqual(result["stage"], "valid-syntax", result)

    def test_no_alternate_reference_substitution(self):
        with patch.object(adapt30, "check_ready", side_effect=AssertionError), patch.object(
            pipeline, "proof_limits"
        ) as pl, patch("unified.r10.search", return_value=("unknown", {})):
            pl.expired.return_value = False
            status, _ = pipeline.search(
                "P0503",
                None,
                None,
                ("WholeReference",),
                None,
                "fixed",
                "WholeReference.model p",
                scope="r20",
            )
            self.assertEqual(status, "unknown")

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean with mathlib required")
    def test_public_json_uses_old_identity_on_current_graph(self):
        raw = batch_size(1)
        result = evaluate.judge.evaluate("P0500", raw, LEAN)
        self.assertEqual(result["whole"], "equivalent", result)
        self.assertEqual(result["submission_sha256"], sha256(raw).hexdigest())
        self.assertTrue(
            any(
                name.endswith("Search500.Full.batchBridge")
                for name in result["effective_check"]["fixed"]["used_lemmas"]
            )
        )

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean with mathlib required")
    def test_deadline_polarity(self):
        for offset, expected in [(1, "equivalent"), (3, "different")]:
            raw = deadline(offset)
            result = evaluate.judge.evaluate("P0503", raw, LEAN)
            self.assertEqual(result["whole"], expected, result)
            self.assertEqual(result["submission_sha256"], sha256(raw).hexdigest())


if __name__ == "__main__":
    unittest.main()
