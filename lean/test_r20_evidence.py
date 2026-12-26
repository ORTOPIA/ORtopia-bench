"""A live R20 proof must close on the supplied expressions, including edits."""

import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import evaluate
import proof_limits
from unified import r20, r20_evidence as routes, structured20


class CurrentWitnessTests(unittest.TestCase):
    def test_only_registered_proofs_no_model_imports(self):
        self.assertEqual(routes._ROUTES.keys(), routes._DIGESTS.keys())
        for pid, (label, kind) in routes._ROUTES.items():
            with self.subTest(problem=pid):
                self.assertIn(pid, r20.supported())
                self.assertIn(kind, routes._CRITERIA)
                assets = list(routes._proofs(pid, label))
                for file, source, names in assets:
                    self.assertIn(file, {"Current.lean", "CheckSubmission.lean", "Search.lean"})
                    self.assertTrue(names)
                    self.assertNotIn(b"native_decide", source)
                    self.assertNotIn(b"sorryAx", source)
                _, bridge, targets = assets[-1]
                self.assertEqual(targets, ["R20Probe.checked"])
                self.assertIn(b"(submitted ", bridge)

    def test_default_route_uses_its_own_interface(self):
        src = routes._default_source()
        self.assertIn("namespace Live494", src)
        self.assertIn("#print axioms checked", src)
        for pid, module, rules in (
            ("P0491", "WholeReference", {"fixed": "WholeReference.model p"}),
            ("P0494", "AllocationVariants", {"fixed": "WholeReference.model p"}),
            ("P0494", "WholeReference", {"branch": "WholeReference.model p"}),
        ):
            self.assertIsNone(routes.check_default(pid, None, None, (module, rules)))

    def test_partial_results_require_all_theorems(self):
        self.assertEqual(routes.diagnostics_default("P0494", None, None), [])
        src = routes.late._read(
            routes.late._BASE / "r20_probes/default491.lean", routes._EXPOSURE
        )
        for target in routes._EXPOSURE_TARGETS:
            self.assertIn(("#print axioms " + target.split(".")[1]).encode(), src)
        with patch.object(routes.basis, "with_mathlib", return_value=None), patch.object(
            routes.basis.rows, "run_lean", return_value="'Live491.unique' depends on axioms: [propext]"
        ):
            self.assertEqual(routes.diagnostics_default("P0491", None, None), [])

    def test_invalid_proof_and_timeout_fall_through(self):
        import subprocess

        for err in (ValueError("not proved"), subprocess.TimeoutExpired("lean", 1)):
            with patch.object(routes, "_check", side_effect=err):
                receipt = {}
                self.assertFalse(routes.verify("P0495", None, None, receipt))
                self.assertNotIn("business_status", receipt)
                self.assertNotIn("whole", receipt)

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "requires Lean and compiled mathlib")
    def test_changed_models_need_a_new_proof(self):
        for pid, edit in (("P0497", {"sense": "max"}),
                          ("P0516", {"feasible": "fun _ _ => True"})):
            with self.subTest(problem=pid), proof_limits.proof_window():
                doc = structured20.example(pid)
                doc["models"]["primary"].update(edit)
                model = structured20.compile_fields(pid, doc)
                with tempfile.TemporaryDirectory() as tmp:
                    work = Path(tmp)
                    compiler, _, _ = r20._build(
                        pid, r20._reference(pid), model, os.environ["LEAN_BIN"], work
                    )
                    receipt = {}
                    self.assertFalse(routes.verify(pid, work, compiler, receipt))
                    self.assertNotIn("business_status", receipt)
                    self.assertNotIn("whole", receipt)


if __name__ == "__main__":
    unittest.main()
