"""Contract coverage and end-to-end tests on independently encoded objectives."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch

import evaluate
from unified import field_trials, fixed_transfer, library, pipeline, r10

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
HERE = Path(__file__).resolve().parent


def submitted_cost(kind):
    """Encode the same stock decision with a declared objective coordinate."""
    d = json.loads((HERE / "whole/examples/P0450.json").read_bytes())
    orig = d["roots"]["raw"]

    def lift(node):
        if node == ["raw"]:
            return ["fst", ["raw"]]
        if isinstance(node, list):
            return [lift(x) for x in node]
        return node

    d.update(
        roots={"raw": "原决策与辅助目标值", "raw.fst": orig, "raw.snd": "辅助目标值"},
        raw_type=["pairType", "Plan", "Value"],
        observe=["fst", ["raw"]],
    )
    for f in d["formulas"]:
        f["expr"] = lift(f["expr"])
    obj = next(f for f in d["formulas"] if f["kind"] == "objective")
    original = obj["expr"]
    score = ["snd", ["raw"]]
    obj["expr"] = score
    label, cond = {
        "score": ("申报目标等于初始库存对应的价值", ["eq", score, original]),
        "epigraph": ("申报目标不低于初始库存对应的价值", ["le", original, score]),
        "shifted": ("申报目标为初始库存对应价值加一", ["eq", score, ["add", original, 1]]),
    }[kind]
    d["formulas"].insert(-1, dict(meaning=label, kind="constraint", expr=cond))
    return json.dumps(d).encode()


class GeneralizationTests(unittest.TestCase):
    def test_all_contracts(self):
        cap = pipeline.capabilities()
        self.assertEqual(cap["live_transfer_problems"], 250)
        self.assertEqual(cap["live_strategy_groups"], 183)
        self.assertEqual(cap["live_strategy_problems"], 69)
        self.assertEqual(cap["field_trial_problems"], 67)
        self.assertEqual(cap["symbolic_transfer_problems"], 2)
        self.assertEqual(cap["direct_specializations"], 6)
        self.assertTrue(cap["proof_required"])
        ids = evaluate.judge.problem_folders()
        self.assertEqual(set(cap["problems"]), set(ids))
        for pid, entry in cap["problems"].items():
            self.assertEqual(entry["current_submission"], "whole-model-1")
            self.assertEqual(
                entry["reference_rules"],
                ["divisible", "wholeUnits"] if pid == "P0462" else ["fixed"],
            )
            self.assertEqual(
                sorted(entry["fixed_source_rounds"]), sorted(entry["live_proof_strategies"])
            )
            self.assertFalse(entry["field_trials"] and entry["symbolic_transfer"])
            self.assertEqual(
                entry["field_trials"] or entry["symbolic_transfer"],
                bool(entry["live_proof_strategies"]),
            )

    def test_traceable_rules_and_live_goals(self):
        plans = {(p.parent.name, p.parent.parent.name): p for p in library.plans()}
        folders = evaluate.judge.problem_folders()
        seen = set()
        for pid, sources in fixed_transfer.routes().items():
            for item in sources:
                key = pid, item["round"]
                self.assertNotIn(key, seen)
                seen.add(key)
                raw = plans[key].read_bytes()
                self.assertEqual(sha256(raw).hexdigest(), item["plan_sha256"])
                targets = json.loads(raw)["targets"]
                self.assertCountEqual(item["targets"], [v for xs in targets.values() for v in xs])
                self.assertLessEqual(
                    set(item),
                    {"targets", "round", "plan_sha256", "rules", "tactics", "direct_sha256"},
                )
            for rule in (["divisible", "wholeUnits"] if pid == "P0462" else ["fixed"]):
                gold = (
                    "WholeReference.model p"
                    if rule == "fixed"
                    else "AllocationVariants.model ." + rule + " p"
                )
                src = fixed_transfer._search(pid, rule, gold)
                self.assertIn("import Submission", src)
                self.assertIn("submitted p", src)
                self.assertIn(gold, src)
                name, mode, text, _ = next(r10._probe_sources(pid, gold, folders[pid] / "lean"))
                self.assertIn("submitted p", text)
                if pid in field_trials._SYMBOLIC:
                    self.assertEqual((name, mode), ("symbolic-transfer", "equivalent"))
                    self.assertIn("#print axioms symbolicLive", text)
                else:
                    self.assertIn(name, {"field-structured", "field-alternate-index"})
                    self.assertEqual(mode, "probe")
        self.assertEqual(len(seen), 183)

    def test_controls_do_not_grade(self):
        for arg in ["--validate-only", "--replay-proofs", "--require-all", "input.json"]:
            rc = subprocess.run(
                [sys.executable, "-B", str(HERE / "evaluate.py"), "P0462", "--verify-routes", arg],
                capture_output=True,
            )
            self.assertEqual(rc.returncode, 2)
            self.assertFalse(rc.stdout)

    def test_objective_encodings(self):
        for name in ("score", "epigraph", "shifted"):
            result = evaluate.judge.validate_submission("P0450", submitted_cost(name))
            self.assertEqual(result["stage"], "valid-syntax", result)

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean 4.8 and mathlib required")
    def test_declared_cost_on_new_submissions(self):
        # No historical candidate or archived classification is an input here.
        paths = Path.read_bytes
        texts = Path.read_text

        def guard(fn):
            def guarded(path, *args, **kwargs):
                if path.name == "Submission.lean" and library.ROOT / "late" in path.parents:
                    raise AssertionError("read archived submission")
                return fn(path, *args, **kwargs)

            return guarded

        with patch.object(Path, "read_bytes", guard(paths)), patch.object(
            Path, "read_text", guard(texts)
        ):
            # A separated cost refutes equality of the exact public values.
            # The business layer also asks whether every reformulation is ruled out.
            for kind, strict, contract, business in [
                ("score", "equivalent", "equivalent", "equivalent"),
                ("epigraph", "different", "equivalent", "equivalent"),
                ("shifted", "different", "separated-cost", "counterexample-needs-review"),
            ]:
                with self.subTest(kind=kind):
                    raw = submitted_cost(kind)
                    res = evaluate.evaluate_bytes("P0450", raw, LEAN)
                    self.assertEqual(res["stage"], "lean", res)
                    self.assertEqual(res["submission_sha256"], sha256(raw).hexdigest())
                    self.assertEqual(res["whole"], strict, res)
                    self.assertEqual(res["contract_status"], contract, res)
                    self.assertEqual(res["supplemental_evidence"]["business_status"], business, res)
                    self.assertEqual(res["business_status"], strict, res)
                    if kind in ("shifted", "epigraph"):
                        self.assertEqual(res["automatic_check"]["verdict"], "fail", res)
                        self.assertNotIn("recovery_scope", res["automatic_check"])
                    if kind == "score":
                        self.assertEqual(res["automatic_check"]["verdict"], "pass", res)


if __name__ == "__main__":
    unittest.main()
