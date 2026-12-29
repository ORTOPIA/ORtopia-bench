"""Offline integrity checks and a real Lean positive/negative control."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import evaluate
import proof_limits
from unified import history, indices, late_adapter, library, pipeline, r9, r20, templates, witnesses
from unified.r10lib import instances

R20_EXAMPLE = library.ROOT / "examples/r20/P0473.json"
LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")


class UnifiedChecks(unittest.TestCase):
    def test_coverage_and_scope(self):
        cap = pipeline.capabilities()
        self.assertEqual(set(cap["problems"]), set(evaluate.judge.problem_folders()))
        self.assertEqual((cap["default_problems"], cap["alternate_problems"]), (250, 40))
        self.assertEqual(cap["template_problems"], 225)
        self.assertEqual(cap["fixed_lemma_problems"], 98)
        self.assertFalse(cap["fixed_lemmas_are_submission_verdicts"])
        self.assertEqual(cap["fixed_form_groups"], 183)
        self.assertEqual(cap["late_rebinding_groups"], 73)
        self.assertEqual(cap["late_whole_bridges"], 24)
        self.assertEqual(cap["timeout_seconds"], 3600)
        self.assertEqual(len(indices._CASES), 5)
        self.assertEqual(len(r9.supported()), 12)
        self.assertEqual(len(history.CASES), 12)
        self.assertEqual(
            cap["problems"]["P0431"]["existing_specialization"], "whole.business_graph.boundedness"
        )

    def test_module_hashes(self):
        names = set()
        for routes in templates.index().values():
            for route in routes:
                self.assertIn(route["source"], {"Submission", "Predicates"})
                names.update(route["modules"].values())
        for oid in names.union(templates.PILOT.values()):
            self.assertEqual(sha256(templates.source(oid)).hexdigest(), oid)
        for pid, spec in r9._specs().items():
            _, targets = r9.theorem_source(pid, spec, "")
            self.assertIn("effective", targets)
        for pid in history.CASES - history.REFERENCE_ONLY:
            self.assertIn("checkedDifference", history.source(pid))

    def test_library_index_and_rebinding(self):
        files = library.plans()
        self.assertEqual(set(files), set((library.ROOT / "late").glob("r*/P????/plan.json")))
        plans = [library.load(p) for p in files]
        self.assertEqual(len(plans), 256)
        self.assertEqual(sum(len(m["modules"]) for m in plans), 716)
        self.assertEqual(sum(len(a) for m in plans for a in m["targets"].values()), 2227)
        self.assertEqual(
            {(pid, r) for pid, rows in late_adapter.routes().items() for r in rows},
            {(m["problem"], m["round"]) for m in plans if m["inputs"]},
        )
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "plan.json"
            p.write_bytes(files[0].read_bytes() + b" ")
            with self.assertRaises(ValueError):
                late_adapter._read(p, sha256(files[0].read_bytes()).hexdigest())

    def test_incomplete_proofs_fail(self):
        for output in (
            "",
            "'A' depends on axioms: [sorryAx]",
            "'A' depends on axioms: [assume_the_goal]",
            "error: bad term\n'A' does not depend on any axioms",
        ):
            with self.assertRaises(ValueError):
                library.audit(output, ["A"])
        self.assertEqual(library.audit("'A' depends on axioms: [propext]", ["A"]), 1)

    def test_fixed_form_constants(self):
        nums = witnesses._numbers()
        self.assertEqual(len(nums), 69)
        for pid, data in nums.items():
            self.assertEqual(witnesses.derive_hints(pid), data)
            self.assertEqual(set(data), {"rounds", "bound", "fields"})
            cases = list(witnesses.trials(pid, instances.defs(pid)))
            self.assertEqual(len(cases), 2)
            for _, src in cases:
                self.assertIn("PlanGraph.Equivalent (gold p) (submitted p)", src)
                self.assertIn("(gold p).accepts d", src)
                self.assertNotIn("Finding.equivalent", src)

    def test_reference_only_lemma_cannot_grade(self):
        note = {"whole": "unknown", "specialized": [{"applies_to_submission": False}]}
        with patch.object(history, "check_ready", return_value=note), patch.object(
            templates, "prove", return_value=None
        ), patch.object(late_adapter, "check_ready", return_value=None):
            result, diagnostics = pipeline.prove("P0364", None, None, "WholeReference")
        self.assertIsNone(result)
        self.assertFalse(diagnostics[0]["applies_to_submission"])

    def test_alternate_input(self):
        for pid in r20.supported():
            schema = r20.schema(pid)
            self.assertEqual(schema["interface"], "r20")
            self.assertIn("WholeReference.lean", schema["reference_modules"])
            self.assertNotIn("Submission.lean", schema["reference_modules"])
            self.assertNotRegex(json.dumps(schema, ensure_ascii=False), r"[\u3400-\u9fff]", pid)
            bindings = {}
            for name, entry in schema["fields"].items():
                self.assertRegex(entry["meaning"], "[A-Za-z]")
                bindings[name] = {"meaning": entry["meaning"]}
            self.assertEqual(r20.terms.Compiler(schema, bindings).mapping, {k: k for k in bindings})
        raw = R20_EXAMPLE.read_bytes()
        self.assertEqual(r20.check("P0473", raw, None, True)["stage"], "valid-syntax")
        self.assertEqual(r20.check("P0473", raw, None)["stage"], "dependency-unavailable")
        for bad in (b"[]", b"{}", b"null", b'{"version":"whole-model-1"}'):
            outcome = r20.check("P0473", bad, None)
            self.assertEqual(outcome["stage"], "invalid-submission")
            self.assertEqual(outcome["whole"], "not-graded")
        with self.assertRaises(ValueError):
            r20.schema(
                next(k for k in evaluate.judge.problem_folders() if k not in r20.supported())
            )

    def test_alternate_fallback_keeps_its_contract(self):
        receipt = {"interface": "r20", "scope": "r20-reference-only"}
        mock = {
            "whole": "different",
            "business_status": "separated-cost",
            "scope": "reference-only",
        }
        with patch.object(
            r20, "_build", return_value=(None, "", "typed current model")
        ), patch.object(
            r20.kernel, "_proof_result", return_value=("unknown", None, None)
        ), patch.object(
            pipeline, "prove", return_value=(mock, [])
        ) as tried, tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            (work / "Submission.lean").write_bytes(b"typed current model")
            (work / "WholeReference.lean").write_bytes(b"alternate reference")
            r20._verify("P0473", {}, {}, None, work, receipt)
        self.assertEqual(receipt["lean_binding"], {
            "compiled_submission_sha256": sha256(b"typed current model").hexdigest(),
            "reference_sha256": sha256(b"alternate reference").hexdigest(),
        })
        self.assertEqual(tried.call_args.kwargs["interface"], "r20")
        self.assertEqual(receipt["scope"], "r20-reference-only")
        self.assertEqual(receipt["business_status"], "separated-cost")

    def test_shared_budget(self):
        with proof_limits.proof_window(), proof_limits.attempt_window(3):
            with proof_limits.proof_window():
                self.assertLessEqual(proof_limits.timeout_seconds(), 3)
        self.assertFalse(proof_limits.expired())

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean 4.8 and mathlib required")
    def test_current_model_in_lean(self):
        original = R20_EXAMPLE.read_bytes()
        mutant = json.loads(original)
        self.assertEqual(mutant["sense"], "min")
        mutant["sense"] = "max"
        for raw, expected in [(original, "equivalent"), (json.dumps(mutant).encode(), "different")]:
            result = r20.check("P0473", raw, LEAN)
            self.assertEqual(result["stage"], "lean", result)
            self.assertEqual(result["submission_sha256"], sha256(raw).hexdigest())
            self.assertEqual(result["whole"], expected, result)
            self.assertEqual(result["scope"], "r20-reference-only")
            self.assertEqual(result["proof_timeout_seconds"], 3600)


if __name__ == "__main__":
    unittest.main()
