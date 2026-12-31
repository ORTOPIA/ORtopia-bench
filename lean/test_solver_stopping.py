"""Check the projected terminal-equity proof against altered policies."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search, solver_stopping as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {
    "raw_type": "(GPlan p) × State",
    "observe": "(Prod.fst x)",
    "feasible": "Measurable Fin.castSucc Fin.succ Option.elim .Policy.price .Input.units .Input.debt",
    "value": "∫⁻",
}
_SUBMITTED = """
open DebtPricingScopes
open scoped ENNReal
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Policy p) ℝ≥0∞ where
  Raw := fun _ => Policy p × (Path p → Fin (p.periods+1) → Nat × ℝ)
  accepts := fun _ => True
  feasible := fun d y =>
    let price := y.1.price
    let state := y.2
    (∀ i, Measurable (price i)) ∧
    (∀ i w v, (∀ k, k < i → w k = v k) → price i w = price i v) ∧
    (∀ i w, price i w ≥ d.minimum ∧ Option.elim d.maximum True (fun b => price i w ≤ b)) ∧
    (∀ w, state w 0 = (d.units,d.debt)) ∧
    (∀ w i, (state w i).1 ≤ d.units) ∧
    ∀ w (i : T p),
      let current := state w i.castSucc
      let n : ℕ := if current.1 ≥ 1 ∧ w i ≥ price i w then 1 else 0
      state w i.succ = (current.1 - n, current.2 - price i w * (n:ℝ))
  observe := fun _ y => y.1
  value := fun d y => ∫⁻ w, ENNReal.ofReal (max (-(y.2 w (Fin.last p.periods)).2) 0) ∂d.joint
  sense := .max
"""


class StoppingTests(unittest.TestCase):
    def test_scope_and_safe_emission(self):
        ref = "abbrev Plan (p : Parameter) := Example.Policy p\ndef model p := Example.model .finalSale p"
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref.replace(".finalSale", ".hold"), _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, value="0")))
        proof = strategy.source(ref, dict(_HINT, value="∫⁻\n#exit"))
        self.assertIn("open Example", proof)
        self.assertNotIn("#exit", proof)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_projected_ledger(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/08_finance_business"
                  / "Debt-Constrained-Dynamic-Pricing_MS(UTD-24)_2018")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        proof = strategy.source(ref, _HINT)
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0487", LEAN, folder, core)
            for name, sub, expected in (
                ("prefix ledger", _SUBMITTED, "equivalent"),
                ("current observation", _SUBMITTED.replace("k < i", "k ≤ i"), "unknown"),
                ("missed last unit", _SUBMITTED.replace("current.1 ≥ 1", "current.1 ≥ 2"), "unknown"),
                ("wrong terminal sign", _SUBMITTED.replace("max (-(", "max (("), "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
