"""The artificial-origin witness must hold for this submission's public graph."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import evaluate
import proof_limits
from unified import r20, r20_evidence as routes, structured20


class OriginTests(unittest.TestCase):
    def test_incomplete_or_unaudited_proof_is_ungraded(self):
        targets = routes._ORIGIN_TARGETS
        full = "".join(f"'{t}' depends on axioms: [propext]\n" for t in targets)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "Submission.lean").write_bytes(b"model")
            (work / "WholeReference.lean").write_bytes(b"reference")
            with patch.object(routes.basis.rows, "run_lean", return_value=full):
                proof = routes._origin_refutation(work, None)
                self.assertEqual(proof["compiled_submission_sha256"], sha256(b"model").hexdigest())
                self.assertEqual(proof["reference_sha256"], sha256(b"reference").hexdigest())
            for invalid in ("", full.splitlines()[0], full.replace("propext", "sorryAx")):
                with patch.object(routes.basis.rows, "run_lean", return_value=invalid):
                    self.assertIsNone(routes._origin_refutation(work, None))
            with patch.object(routes.basis.rows, "run_lean",
                              side_effect=subprocess.TimeoutExpired("lean", 1)):
                self.assertIsNone(routes._origin_refutation(work, None))

    def test_operational_decoder_and_strict_difference_are_independent(self):
        for projected in (True, False):
            for separated in (True, False):
                receipt = {}
                strict = {"status": "different"} if separated else None
                with patch.object(routes, "_check", return_value={} if projected else None), \
                        patch.object(routes, "_origin_refutation", return_value=strict):
                    done = routes.verify("P0174", None, None, receipt)
                self.assertEqual(done, projected or separated)
                self.assertEqual("strict_check" in receipt, separated)
                if done:
                    self.assertEqual(receipt["whole"], "different" if separated else "unknown")
                    self.assertEqual(receipt["business_status"],
                                     "equivalent" if projected else "counterexample-needs-review")
                else:
                    self.assertNotIn("whole", receipt)

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "Lean 4.8 and compiled mathlib required")
    def test_live_origin_obligation_does_not_transfer_to_modified_model(self):
        pid = "P0174"
        doc = structured20.example(pid)
        for changed in (False, True):
            if changed:
                doc["models"]["primary"]["feasible"] = "fun _ _ => True"
            with tempfile.TemporaryDirectory() as tmp, proof_limits.proof_window():
                work = Path(tmp)
                compiled = structured20.compile_fields(pid, doc)
                compiler, _, source = r20._build(pid, r20._reference(pid), compiled,
                                                 os.environ["LEAN_BIN"], work)
                proof = routes._origin_refutation(work, compiler)
                if changed:
                    self.assertIsNone(proof)
                else:
                    self.assertEqual(proof["theorem"], "Origin174.different")
                    self.assertEqual(proof["compiled_submission_sha256"], sha256(source.encode()).hexdigest())


if __name__ == "__main__":
    unittest.main()
