"""Active and inactive precedence constraints need certified time bounds."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_gaps


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_PATTERN = """
if u.dir = v.dir then
  (s+d.inGap ≤ s2 ∧ e+d.outGap ≤ e2) ∨ (s2+d.inGap ≤ s ∧ e2+d.outGap ≤ e)
else e+d.cross ≤ s2 ∨ e2+d.cross ≤ s
let y := if x.pick j r then 1 else 0
x.start j r e ≤ 8*y
check (d.flex j r e) (d.known t i)
"""

_EXAMPLE = """
open GapTransfer
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
structure IntervalPair where
  s : Nat
  e : Nat
  u : Nat
  v : Nat
  a : Nat
  b : Nat
  c : Nat
  same : Bool
  first : Bool
  second : Bool
def fits (x : IntervalPair) :=
  x.s ≤ 8 ∧ x.e ≤ 8 ∧ x.u ≤ 8 ∧ x.v ≤ 8
def gold (_ : Nat) : ModelJudge.Model Unit IntervalPair Nat where
  Raw := fun _ => IntervalPair
  accepts := fun _ => True
  feasible := fun _ x => fits x ∧ (x.first = true → x.second = true →
    safe (x.same = true) x.s x.e x.u x.v x.a x.b x.c)
  observe := fun _ x => x
  value := fun _ x => x.s
  sense := .min
def submitted (_ : Nat) : ModelJudge.Model Unit IntervalPair Nat where
  Raw := fun _ => IntervalPair
  accepts := fun _ => True
  feasible := fun _ x =>
    let m : ℝ := 8 + max (x.a:ℝ) (max (x.b:ℝ) (x.c:ℝ))
    fits x ∧ encode (x.same = true) x.s x.e x.u x.v x.a x.b x.c m
      (m * (2 - bit x.first - bit x.second))
  observe := fun _ x => x
  value := fun _ x => x.s
  sense := .min

def finding : Pilot.Finding (∀ n, PlanGraph.Equivalent (gold n) (submitted n)) := by
  first
  | ortopia_try 250000 =>
    apply Pilot.Finding.equivalent
    intro n
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      have hf : fits x := hx.1
      have h := GapTransfer.bound (x.same = true) x.s x.e x.u x.v x.a x.b x.c x.first x.second
        hf.1 hf.2.1 hf.2.2.1 hf.2.2.2
      refine ⟨x, ⟨hf, ?_⟩, rfl, rfl⟩
      first | exact h.mp hx.2 | exact h.mpr hx.2
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""


class GapsTest(unittest.TestCase):
    def test_roles(self):
        hint = {"feasible": "∃ z : Bool, max a b = 0\n#exit"}
        self.assertTrue(solver_gaps.applicable(_PATTERN, hint))
        self.assertFalse(solver_gaps.applicable(_PATTERN.replace("≤ 8*y", "≤ y"), hint))
        body = solver_gaps.source(_PATTERN, hint)
        self.assertIn("x.start", body)
        self.assertIn("d.inGap", body)
        self.assertNotIn("#exit", body)
        self.assertNotIn("@", body)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_order_projection(self):
        compiler = kernel.basis.with_mathlib(LEAN)
        imports = (*solver_gaps.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        hdr = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        hdr += solver_gaps._KERNEL.replace("@H@", "8")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for source, expected in (
                (_EXAMPLE, "equivalent"),
                (_EXAMPLE.replace("8 + max", "3 + max"), "unknown"),
                (_EXAMPLE.replace("bit x.second", "bit x.first"), "unknown"),
                (_EXAMPLE.replace("x.u ≤ 8", "x.u ≤ 12"), "unknown"),
            ):
                with self.subTest(expected=expected):
                    self.assertEqual(kernel._proof_result(compiler, core, hdr + source),
                                     (expected, None, None))


if __name__ == "__main__":
    unittest.main()
