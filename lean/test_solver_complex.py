"""Regression checks for the matrix and terminal cost transfer."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_complex as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "raw_type": "Complex", "feasible": "Real.sqrt"}
# Independent formulation using the public data and conventional complex arithmetic.
_SUB = """
open scoped BigOperators
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p × ℝ × (Fin p.scenarios → ℝ) ×
    (Fin p.scenarios → Fin (p.steps+1) → Fin p.dim → Fin p.dim → ℂ) × (Fin p.scenarios → ℝ)
  accepts := fun _ => True
  feasible := fun d x =>
    let u := x.1
    let z := x.2.2.2.1
    let e := x.2.2.1
    let loss := x.2.2.2.2
    (∀ j k, 0 ≤ u j k ∧ u j k ≤ 1) ∧
    (∀ s i j, z s 0 i j = Complex.mk (d.initial i j).1 (d.initial i j).2) ∧
    (∀ s (k : Fin p.steps) i j, z s k.succ i j =
      ∑ a, ((if i = a then Complex.mk 1 0 else Complex.mk 0 0) - Complex.mk 0 d.dt *
        (Complex.mk (1 + d.driftNoise s k) 0 * Complex.mk (d.drift i a).1 (d.drift i a).2 +
          ∑ b, Complex.mk (u b k * (1 + d.noise s b k)) 0 *
            Complex.mk (d.channel b i a).1 (d.channel b i a).2)) * z s k.castSucc a j) ∧
    (∀ s, let v := ∑ i, ∑ j, Complex.mk (d.target j i).1 (-(d.target j i).2) * z s (Fin.last p.steps) j i; loss s = 1 - Real.sqrt (v.re^2 + v.im^2) / (p.dim:ℝ)) ∧
    (∀ s, 0 ≤ e s) ∧ (∀ s, loss s - x.2.1 ≤ e s)
  observe := fun _ x => x.1
  value := fun d x =>
    d.weight * (∑ s, d.probability s * x.2.2.2.2 s) +
    (1-d.weight) * (x.2.1 + (1/d.tail) * ∑ s, d.probability s * x.2.2.1 s) +
    d.penalty * ∑ k, ((∑ j, x.1 j k) - 1)^2
  sense := .min
"""


class ComplexTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_matrix_transfer_and_controls(self):
        folder = kernel.basis.LEAN.parent / "optimization_problem_sets/11_information_quantum_technology/Quantum-Control-Under-System-Uncertainty_IJOC(UTD-24)_2025"
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="x")))
        modules = ("WholeReference", "GraphTransfer", "PlanGraph", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0056", LEAN, folder, core)
            for label, sub, expected in (
                    ("pair transfer", _SUB, "equivalent"),
                    ("conjugate sign", _SUB.replace("(-(d.target j i).2)", "(d.target j i).2"), "unknown"),
                    ("objective", _SUB.replace("d.penalty *", "2 * d.penalty *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
