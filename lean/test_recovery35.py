"""Check recovery against public outputs, including a private-only witness."""
from hashlib import sha256
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from unified import gap31, recovery35
from whole import basis


class RecoveryTests(unittest.TestCase):
    def test_recovery_goals_cover_complete_graphs(self):
        for name in recovery35.PINS:
            with self.subTest(name=name):
                code = recovery35.source(name)
                self.assertIn("theorem ortopiaRecovery", code)
                self.assertIn("#print axioms ortopiaRecovery", code)
                self.assertIn("WholeReference.model p", code)
                if name in ("Public", "Advertising"):
                    self.assertIn("recover d ((submitted p).observe d y)", code)
                else:
                    self.assertIn("PlanGraph.Reachable (submitted p)", code)
                    self.assertIn("(WholeReference.model p).accepts d", code)

    def test_weaker_scopes_never_grant_recovery(self):
        for pid, scope in (("P0446", "policy-on-observed-histories"),
                           ("P0458", "joint-volume-and-cost"),
                           ("P0460", "catalog-preserving-all-actions"),
                           ("P0415", "schedule-projection-and-extension")):
            with self.subTest(problem=pid):
                self.assertIsNone(recovery35.strategy(pid, scope))

    def test_audits_and_fallback_are_independent(self):
        transfer = "'ortopiaTransfer' depends on axioms: [propext]\n"
        recovery = "'ortopiaRecovery' depends on axioms: [propext]\n"
        args = ("P0000", ["Proof"], {"StrictCheck.Decoded"}, None, None)
        for log in (transfer, recovery, transfer + recovery + recovery,
                    transfer + recovery.replace("propext", "sorryAx")):
            with patch.object(basis.rows, "run_lean", return_value=log):
                with self.assertRaises(ValueError):
                    gap31.check(*args)
        with patch.object(basis.rows, "run_lean", side_effect=[ValueError("type mismatch"), transfer]):
            self.assertNotIn("recovery_proof", gap31.check(*args))
        with patch.object(basis.rows, "run_lean", return_value=transfer + recovery) as run:
            evidence = gap31.check(*args)
            run.assert_called_once()
            proof = evidence["recovery_proof"]
            self.assertEqual(proof["theorems"], ["ortopiaRecovery"])
            self.assertEqual(proof["gate_sha256"], sha256(run.call_args.args[3].encode()).hexdigest())
            self.assertEqual(proof["audit_sha256"], evidence["audit_sha256"])

    @unittest.skipUnless(os.getenv("LEAN_BIN"), "requires Lean")
    def test_private_bit_cannot_repair_a_constant_public_output(self):
        compiler = os.environ["LEAN_BIN"]
        root = Path(__file__).parent
        model = """import PlanGraph
abbrev GParam := Unit
abbrev GInput (_ : GParam) := Unit
abbrev GPlan (_ : GParam) := Bool
def WholeReference.model (_ : GParam) : ModelJudge.Model Unit Bool Bool :=
  ⟨fun _ => Bool,fun _ => True,fun _ _ => True,fun _ x => x,fun _ x => x,.min⟩
def submitted (p : GParam) : ModelJudge.Model Unit Bool Bool :=
  {WholeReference.model p with observe := PUB}
theorem StrictCheck.Decoded : ∀ p : GParam,
    ∃ out : (d : GInput p) → (submitted p).Raw d → GPlan p,
      PlanGraph.Equivalent (WholeReference.model p) {submitted p with observe := out} :=
  fun _ => ⟨fun _ x => x,rfl,fun _ _ _ _ => Iff.rfl⟩
"""
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)

            def compile_module(name, src):
                (work / (name + ".lean")).write_text(src, encoding="utf8")
                basis.rows.run_lean(compiler, work, ["-o", name + ".olean", name + ".lean"])

            for filename in ("lean_equivalence/ModelJudge.lean", "whole/PlanGraph.lean"):
                compile_module(Path(filename).stem, (root / filename).read_text(encoding="utf8"))
            for expected, observe in ((True, "fun _ x => x"), (False, "fun _ _ => false")):
                compile_module("Submission", model.replace("PUB", observe))
                baseline = "import Submission\n#print axioms StrictCheck.Decoded\n"
                _, log, evidence = recovery35.check("P0000", "plan-decoder", baseline, compiler, work)
                basis.rows.audit(log, ["StrictCheck.Decoded"])
                self.assertEqual(evidence is not None, expected)
