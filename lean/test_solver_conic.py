"""Conic normalization must preserve each observed coordinate and every cost."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_conic


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_REF = """
namespace Ellipse
def total : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => total n (fun j => f j.castSucc) + f (Fin.last n)
def sq (v : ℝ) := v*v
def dist2 {n : ℕ} (a : Fin n → ℝ) := total n (fun i => sq (a i))
structure Choice (n : ℕ) where
  pos : Fin n → ℝ
  level : ℝ
  l : ℝ
  v : ℝ
  u : Fin n → ℝ
  k : Fin n → ℝ
  w : ℝ
def reference {n : ℕ} (root : ℝ → ℝ) (_ : Unit) (x : Choice n) : Prop :=
  root (sq x.level) ≤ x.w ∧ (∀ i, 0 ≤ x.u i ∧ 0 ≤ x.k i) ∧
  sq (root (dist2 x.pos)) + (1/4) * x.v ≤ x.l
def referenceCost {n : ℕ} (_ : Unit) (x : Choice n) :=
  x.w + (1/(n : ℝ))*total n x.u
end Ellipse
namespace WholeReference
private noncomputable def normRoot (v : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r * r = v then Classical.choose h else 0
abbrev Plan (n : ℕ) := (Fin n → ℝ) × ℝ
def model (n : ℕ) : ModelJudge.Model Unit (Plan n) ℝ where
  Raw := fun _ => Ellipse.Choice n
  accepts := fun _ => True
  feasible := Ellipse.reference normRoot
  value := Ellipse.referenceCost
  observe := fun _ x => (x.pos, x.level)
  sense := .min
end WholeReference
def gold := WholeReference.model
"""

_RAW = "WholeReference.Plan n × ℝ × ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)"
_SUB = """
def submitted (n : ℕ) : ModelJudge.Model Unit (WholeReference.Plan n) ℝ where
  Raw := fun _ => @raw@
  accepts := fun _ => True
  feasible := fun _ x =>
    let ⟨⟨a,b⟩,l,v,w,u,k⟩ := x
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ k i) ∧ Real.sqrt (b^2) ≤ w ∧
      (∑ i, (a i)^2) + v/4 ≤ l
  value := fun _ x =>
    let ⟨_,_,_,w,u,_⟩ := x
    w + (∑ i, u i)/(n : ℝ)
  observe := fun _ x => x.1
  sense := .min
""".replace("@raw@", _RAW)


class ConeTests(unittest.TestCase):
    def test_detection(self):
        candidate = {"raw_type": _RAW, "observe": "(Prod.fst x)", "feasible": _SUB + "#exit"}
        self.assertTrue(solver_conic.applicable(_REF, candidate))
        self.assertFalse(solver_conic.applicable(_REF, dict(candidate, observe="x")))
        self.assertNotIn("#exit", solver_conic.source(_REF, candidate))

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_transfer(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        imports = (*solver_conic.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for sub, status in ((_SUB, "equivalent"), (_SUB.replace("v/4", "v/3"), "unknown"),
                                (_SUB.replace("w + (∑", "w + 1 + (∑"), "unknown")):
                with self.subTest(sub=sub):
                    src = header + _REF + sub + solver_conic.source(_REF, {})
                    self.assertEqual(kernel._proof_result(compiler, core, src), (status, None, None))


if __name__ == "__main__":
    unittest.main()
