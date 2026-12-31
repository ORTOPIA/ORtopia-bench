"""An inactive coefficient does not necessarily remove a public decision."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_boundary_rows as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": "(((WholeReference.Input.enabled d) v5) = false) → (v = false)"}

_REF = """
namespace WholeReference
structure Parameter where
  units : Nat
  options : Fin units → Nat
structure Input (p : Parameter) where
  enabled : Fin p.units → Bool
  rate : ℝ
structure Switches (p : Parameter) where
  chosen : Fin p.units → Bool
structure Reply (p : Parameter) (i : Fin p.units) where
  speed : Fin (p.options i) → ℝ
structure Plan (p : Parameter) where
  switches : Switches p
  reply : (i : Fin p.units) → Reply p i

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.rate
  feasible := fun d x => ∀ i, (if d.enabled i then x.switches.chosen i else false) = false
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold := WholeReference.model
"""

_SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ i, d.enabled i = false → x.switches.chosen i = false
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""



_SIGNED_REF = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  items : Nat
  extra : Nat
  bands : Nat
abbrev Item (p : Parameter) := Fin p.items
abbrev Block (p : Parameter) := Fin (2*(p.extra+1))
abbrev Channel := Fin 2
abbrev special : Channel := 1
structure Input (p : Parameter) where
  factor : Item p → ℝ
  size : Item p → ℝ
  low : Fin p.bands → ℝ
structure Plan (p : Parameter) where
  q : Item p → Block p → Channel → ℝ
  band : Item p → Block p → Fin p.bands
def amount {p : Parameter} (d : Input p) (x : Plan p) (i : Item p) (j : Block p) (m : Channel) :=
  d.factor i * d.size i * x.q i j m
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, 0 < d.size i
  feasible := fun d x =>
    (∀ i, (∑ j, x.q i j special) = 1) ∧
    ∀ i j, d.low (x.band i j) ≤ amount d x i j special ∧ 0 ≤ amount d x i j special
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""

_SIGNED_SUB = """
open WholeReference
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => (∀ i, (∑ j, x.q i j special) = 1) ∧
    ∀ i j, d.low (x.band i j) ≤ amount d x i j special
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""

class BoundaryRowsTest(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_nonnegative_amount(self):
        imports = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("missing sign", _SIGNED_REF, _SIGNED_SUB, ("different", (1, 1, 0), None)),
                ("sign restored", _SIGNED_REF, _SIGNED_SUB.replace("≤ amount d x i j special",
                 "≤ amount d x i j special ∧ 0 ≤ amount d x i j special"), ("unknown", (1, 1, None), None)),
                ("positive factor", _SIGNED_REF.replace("0 < d.size i", "0 < d.size i ∧ 0 < d.factor i"),
                 _SIGNED_SUB, ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    hint = {"observe": "x", "feasible": sub}
                    self.assertEqual(strategy.profile(ref, hint), "negative-density")
                    src = header + ref + sub + strategy.trial(ref, hint) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), expected)

    def test_select_and_isolate_candidate(self):
        self.assertEqual(strategy.profile(_REF, _HINT), "masked-switch")
        self.assertTrue(strategy.applicable(_REF, _HINT))
        self.assertFalse(strategy.applicable(_REF, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(_REF, {"observe": "x", "feasible": "True"}))
        self.assertFalse(strategy.applicable(_REF, dict(_HINT, feasible=_HINT["feasible"].replace("enabled", "other"))))
        text = strategy.trial(_REF, dict(_HINT, feasible=_HINT["feasible"] + "\n#exit"), 1)
        self.assertIn("namespace Trial1", text)
        self.assertNotIn("#exit", text)
        with self.assertRaises(ValueError):
            strategy.trial(_REF, _HINT, "1\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_masked_switch(self):
        imports = (*strategy.IMPORTS, "Mathlib.Data.Real.Basic", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in imports) + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        same = _SUB.replace("d.enabled i = false → x.switches.chosen i",
                            "(if d.enabled i then x.switches.chosen i else false)")
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, expected in (
                ("forced off", _REF, _SUB, ("different", (1, 1, 0), None)),
                ("same mask", _REF, same, ("unknown", (1, 1, None), None)),
                ("unavailable witness", _REF.replace("0 < d.rate", "0 < d.rate ∧ ∀ i, d.enabled i = true"),
                 _SUB, ("unknown", (1, 0, None), None)),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    src = header + ref + sub + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), expected)


if __name__ == "__main__":
    unittest.main()
