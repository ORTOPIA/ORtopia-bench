"""Raw differences and exact auxiliary completions are independent checks."""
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


class RecoveryTests(unittest.TestCase):
    def test_all_obligations_and_current_artifacts_are_required(self):
        proof = dict(theorems=["R20.graph", "R20Probe.checked"],
                     module_sha256={"Current.lean": "current"},
                     audit_sha256={"Current.lean": "log"},
                     compiled_submission_sha256="submitted", reference_sha256="reference")
        audits = [f"'{name}' depends on axioms: [propext]\n" for name in routes._RECOVERY_TARGETS]
        full = "".join(audits)
        with patch.object(routes.basis.rows, "run_lean", return_value=full):
            check = routes._recover174(None, None, proof)
            self.assertEqual(check["theorem"], "Recovery174.graph")
            self.assertEqual(check["module_sha256"]["Current.lean"], "current")
            self.assertEqual(check["compiled_submission_sha256"], "submitted")
            self.assertEqual(check["reference_sha256"], "reference")
        for missing in audits:
            with patch.object(routes.basis.rows, "run_lean", return_value=full.replace(missing, "")):
                self.assertIsNone(routes._recover174(None, None, proof))
        for invalid in (full + audits[-1], full.replace("propext", "sorryAx")):
            with patch.object(routes.basis.rows, "run_lean", return_value=invalid):
                self.assertIsNone(routes._recover174(None, None, proof))
        with patch.object(routes.basis.rows, "run_lean",
                          side_effect=subprocess.TimeoutExpired("lean", 1)):
            self.assertIsNone(routes._recover174(None, None, proof))

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "Lean 4.8 and compiled mathlib required")
    def test_observation_change_cannot_inherit_completion(self):
        pid = "P0174"
        for modified in (False, True):
            doc = structured20.example(pid)
            if modified:
                doc["models"]["primary"]["observe"] = (
                    "fun d x => ⟨x.assignment, x.robotVisits, x.pickerVisits, x.quantity, "
                    "x.item, x.robotPath, x.pickerPath, x.queue, fun _ _ => 0, "
                    "x.pickerArrival, x.pickStart⟩"
                )
            with tempfile.TemporaryDirectory() as tmp, proof_limits.proof_window():
                work = Path(tmp)
                model = structured20.compile_fields(pid, doc)
                compiler, _, source = r20._build(pid, r20._reference(pid), model,
                                                 os.environ["LEAN_BIN"], work)
                receipt = {}
                routes.verify(pid, work, compiler, receipt)
                if modified:
                    self.assertNotIn("recovery_proof", receipt)
                    self.assertNotEqual(receipt.get("business_status"), "equivalent")
                else:
                    check = receipt["recovery_proof"]
                    self.assertTrue(check["audited"] and check["applies_to_submission"])
                    self.assertEqual(check["scope"], "auxiliary-completion")
                    self.assertEqual(check["compiled_submission_sha256"], sha256(source.encode()).hexdigest())
                    self.assertEqual(check["reference_sha256"], receipt["strict_check"]["reference_sha256"])
                    self.assertEqual(receipt["strict_check"]["status"], "different")
                    self.assertEqual(receipt["whole"], "different")
                    self.assertEqual(check["status"], "equivalent")


if __name__ == "__main__":
    unittest.main()
