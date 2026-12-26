"""The decoder and the strict graph are checked on the same submitted model."""
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import evaluate
import proof_limits
from unified import strict34
from whole import basis, general_kernel


def decoder():
    return dict(status="unknown", business_status="equivalent",
                modules={"Proof": "live-proof"}, reference_sha256="reference",
                compiled_submission_sha256="submission")


class StrictGraphTests(unittest.TestCase):
    def test_pinned_sources_bind_the_unconverted_model(self):
        for pid in strict34.PINS:
            code = strict34.source(pid)
            with self.subTest(problem=pid):
                self.assertTrue(code.startswith(("import Proof\n", "import PlanGraph\nimport Submission\n")))
                self.assertIn("theorem separate : ¬ ∀ q, PlanGraph.Equivalent "
                              "(WholeReference.model q) (submitted q) := by", code)
                self.assertIn("#print axioms Strict34.separate", code)

    def test_no_inherited_answer_on_missing_or_changed_proof(self):
        with patch.object(basis.rows, "run_lean") as run:
            for fields in ({"status": "different"}, {"modules": {}},
                           {"business_status": "unknown"}, {"reference": "Other.lean"}):
                self.assertIsNone(strict34.check_ready("P0202", None, None, dict(decoder(), **fields)))
            with proof_limits.attempt_window(3):
                self.assertIsNone(strict34.check_ready("P0202", None, None, decoder()))
            run.assert_not_called()
            for value in ("", "'Strict34.separate' depends on axioms: [sorryAx]",
                          ValueError("term mismatch"), subprocess.TimeoutExpired("lean", 1)):
                run.side_effect = [value]
                with proof_limits.proof_window():
                    proof_limits.mark_phase("decision-transfer")
                    self.assertIsNone(strict34.check_ready("P0202", None, None, decoder()))
                    self.assertEqual(proof_limits.current_phase(), "decision-transfer")

    def test_direct_probe_without_decoder(self):
        with TemporaryDirectory() as d, patch.object(basis.rows, "run_lean") as run:
            root = Path(d)
            (root / "Submission.lean").write_bytes(b"new")
            (root / "WholeReference.lean").write_bytes(b"ref")
            self.assertIsNone(strict34.standalone("P0458", root, "compiler"))
            run.assert_not_called()
            run.return_value = "'Strict34.separate' depends on axioms: [sorryAx]"
            self.assertIsNone(strict34.standalone("P0206", root, "compiler"))
            run.return_value = "'Strict34.separate' depends on axioms: [propext, Quot.sound]"
            result = strict34.standalone("P0206", root, "compiler")
            self.assertEqual(result["whole"], "different")
            self.assertEqual(result["strict_check"]["modules"], {})
            self.assertEqual(result["business_status"], "counterexample-needs-review")

    def test_decoded_and_original_graph_use_separate_evidence(self):
        fixed = decoder()
        log = "'Strict34.separate' depends on axioms: [propext, Classical.choice, Quot.sound]"
        with patch.object(basis.rows, "run_lean", return_value=log) as run:
            strict = strict34.check_ready("P0202", "directory", "compiler", fixed)
            run.assert_called_once_with("compiler", "directory", ["--stdin"], strict34.source("P0202"))
        result = dict(whole="unknown", business_status="equivalent",
                      scope="invertible-index-shift", effective_check={"fixed": fixed})
        fixed["identity_graph"] = dict(strict, compiled_submission_sha256="other")
        general_kernel._check_identity("P0202", None, None, "", result)
        self.assertEqual(result["whole"], "unknown")
        fixed["identity_graph"] = strict
        general_kernel._check_identity("P0202", None, None, "", result)
        self.assertEqual(result["whole"], "different")
        self.assertEqual(result["strict_check"]["theorems"], ["Strict34.separate"])
        self.assertEqual(result["business_status"], "equivalent")
        self.assertEqual(result["effective_check"]["fixed"], decoder())
