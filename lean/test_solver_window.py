"""Domain-sensitive algebra must not certify a changed charge."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_window


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_EXAMPLE = """
namespace WholeReference
structure Data where
  v : ℝ
  m : ℝ
structure Policy where
  q : ℝ
  b : ℝ
  s : ℝ
def model (_ : Nat) : ModelJudge.Model Data Policy ℝ where
  Raw := fun _ => Policy
  sense := .min
  accepts := fun d => d.v > 0
  feasible := fun _ x => x.q > 0 ∧ x.q ≤ x.b ∧ x.b < x.s
  observe := fun _ x => x
  value := fun d x =>
    let q := x.q
    let b := x.b
    let s := x.s
    let r := s-b
    let t := 2*s-r-q
    if d.m = 0 then
      4*((3*s^2-3*s*r+r^2)-q^2)/(3*t)+(2/q+5)*d.v/t+(3/r+6)*d.v/t
    else
      let h := fun y => Real.exp (-(2*d.m/d.v)*y)
      let a := h q - 1
      let c := h s - h b
      let z := r*a-q*c
      4*(((s^2-b^2)*a-q^2*c)/(2*z)-d.v/(2*d.m)) +
        ((3+6*r)*a+(2+5*q)*c)*d.m/z
end WholeReference
def gold := WholeReference.model
def submitted (_ : Nat) : ModelJudge.Model WholeReference.Data WholeReference.Policy ℝ where
  Raw := fun _ => WholeReference.Policy
  sense := .min
  accepts := fun _ => True
  feasible := fun _ x => x.q > 0 ∧ x.q ≤ x.b ∧ x.b < x.s
  observe := fun _ x => x
  value := fun d x =>
    let k := 2*d.m/d.v
    let p := fun y => if d.m = 0 then y/x.s else
      (1-Real.exp (0-k*y))/(1-Real.exp (0-k*x.s))
    let n := p x.q / (1-p x.b)
    let t := fun y => if d.m = 0 then y*(x.s-y)/d.v else (x.s*p y-y)/d.m
    let w := fun y => if d.m = 0 then y*(x.s*x.s-y*y)/(3*d.v)
      else (x.s*x.s/(2*d.m)-d.v*x.s/(2*(d.m*d.m)))*p y - y*y/(2*d.m) + d.v*y/(2*(d.m*d.m))
    (4*(w x.q + n*w x.b) + n*(3+6*(x.s-x.b)) + (2+5*x.q))/(t x.q+n*t x.b)
"""


class CostTests(unittest.TestCase):
    def test_detection(self):
        self.assertTrue(solver_window.applicable(_EXAMPLE, {"value": _EXAMPLE}))
        self.assertFalse(solver_window.applicable(_EXAMPLE, {"value": "1"}))
        self.assertNotIn("#exit", solver_window.source(_EXAMPLE, {"value": "#exit"}))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_renewal_cost(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        imports = (*solver_window.IMPORTS, "GraphTransfer", "PlanGraph", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for example, expected in (
                    (_EXAMPLE, "equivalent"),
                    (_EXAMPLE.replace("2+5*x.q", "2+7*x.q"), "unknown")):
                with self.subTest(expected=expected):
                    result = kernel._proof_result(compiler, core,
                              header + example + solver_window.source(example, {}))
                    self.assertEqual(result, (expected, None, None))


if __name__ == "__main__":
    unittest.main()
