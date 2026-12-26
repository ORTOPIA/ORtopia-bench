"""Live observation semantics and separation of public and interpreted evidence."""

from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import evaluate
from unified import r9
from whole import basis, business_graph, effective_search, reviewed_proofs
import proof_limits

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")


class CurrentSubmissionTests(unittest.TestCase):
    def test_only_registered_formats_are_advertised(self):
        judge = evaluate.judge
        supported = judge.shorthand_problems()
        folders = judge.problem_folders()
        for pid, path in folders.items():
            with self.subTest(pid=pid):
                status = judge.problem_status(pid, path)
                formats = status["accepted_input_formats"]
                self.assertIn("whole-model-1", formats)
                self.assertEqual("formula-meaning-1" in formats, pid in supported)
        unsupported = next(pid for pid in folders if pid not in supported)
        result = judge.validate_shorthand(unsupported, b"{}")
        self.assertEqual(result["stage"], "invalid-submission")
        self.assertIn("whole-model-1", result["reason"])

    def test_inapplicable_review_allows_independent_proof(self):
        for pid, route in (("P0057", "_separate"), ("P0531", "_special")):
            with self.subTest(pid=pid), patch.object(
                reviewed_proofs, "prove", side_effect=ValueError("inapplicable")
            ), patch.object(effective_search, route, return_value={"status": "alternative"}) as run:
                outcome = effective_search.check(
                    pid, None, None, "", "", {}, [], "unknown", real=False
                )
                run.assert_called_once()
                self.assertEqual(outcome["status"], "alternative")
                self.assertEqual(outcome["issues"][0]["step"], "reviewed")

    def test_interpretation_cannot_hide_strict_result(self):
        # This test exercises receipt merging only. Both proof engines are mocked.
        pid = "P0519"
        fixed = dict(status="equivalent-under-interpretation", scope="test interpretation")
        evidence = dict(
            whole="unknown",
            business_status=fixed["status"],
            effective_check={"fixed": fixed},
            certificate="interpreted-plan-equivalence",
        )
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            (work / "Submission.lean").write_text("test submission", encoding="utf8")
            with patch.object(reviewed_proofs, "REPLAY_FIRST", False), patch.object(
                r9.basis, "with_mathlib", return_value=None
            ), patch.object(r9.kernel, "_find", return_value="test"), patch.object(
                r9.kernel, "_proof_result", return_value=("different", None, None)
            ), patch.object(
                r9, "_prove", return_value=evidence
            ):
                result = r9.check_ready(pid, work, None)
        self.assertEqual(result["whole"], "different")
        self.assertEqual(result["strict_check"]["status"], "different")
        self.assertEqual(result["effective_check"]["fixed"], fixed)
        self.assertEqual(result["certificate"], "refutation-of-whole-equivalence")
        self.assertEqual(result["interpretation_certificate"], "interpreted-plan-equivalence")

    @unittest.skipUnless(LEAN, "Lean executable required")
    def test_decoders_read_the_current_public_observation(self):
        # Reuse each decoder declaration verbatim with a small nonidentity
        # observation. No historical submissions or model outputs are needed.
        tiny = """
set_option autoImplicit false
abbrev GParam := Unit
abbrev GInput (_ : GParam) := Nat
abbrev GPlan (_ : GParam) := Nat
abbrev GValue (_ : GParam) := Nat
structure ModelJudge.Model (I P V : Type) where
  accepts : I → Prop
  feasible : I → P → Prop
  value : I → P → V
  observe : I → P → P
def submitted (_ : GParam) : ModelJudge.Model Nat Nat Nat :=
  ⟨fun _ => True, fun _ _ => True, fun _ x => x, fun d x => x + d + 10⟩
def historyData (d : Nat) := d + 1
def decode (_ : Nat) (x : Nat) := x + 20
def total {p : GParam} (_ : Nat) (x : GPlan p) := x + 20
def canon {p : GParam} (_ : Nat) (x : GPlan p) := x + 20
def canonical {p : GParam} (x : GPlan p) := x + 20
"""
        for name in ("review_P0082", "P0506", "review_P0506", "P0531", "P0539"):
            body = (reviewed_proofs.HERE / (name + ".lean")).read_text(encoding="utf8")
            start = body.index("def output (p : GParam)")
            declaration = body[start : body.index("}", start) + 1]
            expected = 38 if name == "review_P0082" else 37
            tiny += f"\nnamespace Test_{name}\n{declaration}\n"
            tiny += f"example : (output ()).observe 2 5 = {expected} := rfl\nend Test_{name}\n"
        run = subprocess.run(
            [LEAN, "--stdin"], input=tiny, encoding="utf8", capture_output=True, timeout=30
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    @unittest.skipUnless(LEAN, "Lean executable required")
    def test_period_swap_reads_reported_plan(self):
        _, _, decode, src = business_graph._PROOFS["P0215"]
        declaration = next(s for s in src.splitlines() if s.startswith("def output"))
        tiny = (
            """
abbrev GParam := Unit
abbrev GPlan (_ : GParam) := Nat
structure M where
  observe : Nat → Nat → Nat
def submitted (_ : GParam) : M := ⟨fun d x => x + d + 10⟩
namespace Reload
def swapPeriod {p : GParam} (x : GPlan p) := x + 20
"""
            + declaration
            + """
example : (output ()).observe 2 5 = 37 := rfl
end Reload
def finalDecode (p : GParam) : Nat → Nat → Nat := """
            + decode
            + """
example : finalDecode () 2 5 = 37 := rfl
"""
        )
        run = subprocess.run(
            [LEAN, "--stdin"], input=tiny, encoding="utf8", capture_output=True, timeout=30
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean and mathlib required")
    def test_omitted_order_is_not_a_sales_report(self):
        # Keep all private information identical. A constant third coordinate
        # cannot count as either the order or its expected sales.
        _, _, _, src = business_graph._PROOFS["P0473"]
        guard = src[src.index("namespace RecoverOrder") : src.index("theorem orderEquivalent")]
        template = """
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
noncomputable section
abbrev GParam := Unit
abbrev GInput (_ : GParam) := Unit
structure Report where
  subsidy : ℝ
  price : ℝ
  units : ℝ
abbrev GPlan (_ : GParam) := Report
structure M where
  Raw : Unit → Type
  observe : (d : Unit) → Raw d → Report
def submitted (_ : GParam) : M where
  Raw := fun _ => ℝ × ℝ × ℝ
  observe := fun _ y => ⟨y.1,y.2.1,$quantity⟩
"""
        compiler = basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as td, proof_limits.proof_window():

            def check(quantity):
                source = template.replace("$quantity", quantity) + guard + "end RecoverOrder\nend\n"
                output = basis.rows.run_lean(compiler, Path(td), ["--stdin"], source)
                basis.rows.audit(output, ["RecoverOrder.verifiedReport"])

            check("y.2.2")
            with self.assertRaisesRegex(ValueError, "tactic|type mismatch|unsolved goals"):
                check("0")


if __name__ == "__main__":
    unittest.main()
