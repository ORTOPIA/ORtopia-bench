"""Positive and adversarial checks for projected auxiliary variables."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_auxiliary as aux


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_EMPTY = """
namespace WholeReference
structure Parameter where
  n : Nat
structure Input (p : Parameter) where
  unit : ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Fin p.n → Nat) ℝ where
  Raw := fun _ => Fin p.n → Nat
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold := WholeReference.model
def submitted (p : GParam) : ModelJudge.Model (GInput p) (Fin p.n → Nat) ℝ where
  Raw := fun _ => (Fin p.n → Nat) × (Nat → Fin p.n)
  accepts := fun _ => True
  feasible := fun _ _ => True
  observe := fun _ x => x.1
  value := fun _ _ => 0
  sense := .min
"""
_HINT = {"observe": "(Prod.fst x)", "raw_type": "(GPlan p × (Nat → Fin (WholeReference.Parameter.n p)))"}

_ORDER = """
namespace WholeReference
structure Plan (p : Nat) where
  seq : Fin (p+1) → Nat
structure Lift (p : Nat) extends Plan p where
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
def model (p : Nat) : ModelJudge.Model ℝ (Plan p) ℝ where
  Raw := fun _ => Lift p
  accepts := fun _ => True
  feasible := fun _ x => x.a ≤ x.b ∧ ∀ i j, i ≤ j → x.seq i ≤ x.seq j
  observe := fun _ x => x.toPlan
  value := fun _ x => x.c + x.e
  sense := .min
end WholeReference
def gold := WholeReference.model
def submitted (p : Nat) : ModelJudge.Model ℝ (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × (ℝ × ℝ) × ℝ × ℝ
  accepts := fun _ => True
  feasible := fun _ x =>
    (∀ i : Fin p, x.1.seq (Fin.castSucc i) ≤ x.1.seq i.succ) ∧ x.2.1.1 ≤ x.2.1.2
  observe := fun _ x => x.1
  value := fun _ x => x.2.2.1 + x.2.2.2
  sense := .min
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
class AuxiliaryTest(unittest.TestCase):
    def test_lifts(self):
        imports = (*aux.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for ref, want in (
                (_EMPTY, ("different", (1, 1, 0), None)),
                (_EMPTY.replace("Nat → Fin p.n", "Nat → Nat"), ("unknown", (1, 1, None), None)),
                (_EMPTY.replace("accepts := fun _ => True", "accepts := fun _ => False"),
                 ("unknown", (1, 0, None), None)),
            ):
                src = header + ref + aux.trial(ref, _HINT) + "end\n"
                self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)
            for ref, want in (
                (_ORDER, "equivalent"),
                (_ORDER.replace("≤ x.1.seq", "< x.1.seq"), "unknown"),
                (_ORDER.replace("+ x.2.2.2", "- x.2.2.2"), "unknown"),
            ):
                src = header + ref + aux.source(ref, {})
                self.assertEqual(kernel._proof_result(compiler, core, src), (want, None, None))


if __name__ == "__main__":
    unittest.main()
