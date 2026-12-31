"""Check process-boundary proposals against independent, renamed models."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_rates as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"raw_type": "(GPlan p)", "observe": "x"}
_BASE = """
namespace WholeReference
structure Parameter where
  State : Type
  World : Type
"""
_TAIL = """
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""
_JUMP = _BASE + """
structure Input (p : Parameter) where
  origin : p.State
  backward : ℝ → ℝ
  forward : ℝ → ℝ
  prior : (p.State → ℝ) → p.State → ℝ
structure Plan (p : Parameter) where
  level : p.State → ℝ
  fee : p.State → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ r : ℝ, 0 ≤ r ∧ r ≤ 1 →
    0 ≤ d.forward r ∧ (d.backward (d.forward r)) = r
  feasible := fun d x => (d.prior x.level d.origin) = 0 ∧ ∀ h, d.prior x.level h = 0
""" + _TAIL

_MARKET = _BASE + """
structure Input (p : Parameter) where
  ceiling : ℝ
  floor : ℝ
  rate : p.State → ℝ → ℝ
  optimum : p.State → ℝ
structure Plan (p : Parameter) where
  ask : p.State → p.World → ℝ → ℝ
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun d => d.floor < d.ceiling ∧
    (∀ c x, d.floor ≤ x ∧ x ≤ d.ceiling → 0 ≤ d.rate c x ∧ d.rate c x ≤ 1) ∧
    (∀ c, ∃ x, (d.floor ≤ x ∧ x ≤ d.ceiling) ∧ 1 ≤ x * d.rate c x) ∧
    (∀ c x y t, (d.floor ≤ x ∧ x ≤ d.ceiling) ∧ (d.floor ≤ y ∧ y ≤ d.ceiling) ∧ 0 ≤ t ∧ t ≤ 1 →
      ∃ w, (d.floor ≤ w ∧ w ≤ d.ceiling) ∧ d.rate c w = t*d.rate c x + (1-t)*d.rate c y ∧
        w*d.rate c w ≥ t*x*d.rate c x + (1-t)*y*d.rate c y) ∧
    (∀ c, d.optimum c = sSup (Set.range (fun f : ℝ → ℝ =>
      if d.floor ≤ f 0 then f 0 * (if f 0 = 0 then 0 else d.rate c (f 0)) else 0)))
  feasible := fun d x => ∀ c w t, 0 ≤ t ∧ t ≤ 1 → d.floor ≤ x.ask c w t ∨ x.ask c w t = 0
""" + _TAIL

_SUB = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => @rows@
  observe := fun _ x => x
  value := fun _ _ => 0
  sense := .min
"""


class RateTest(unittest.TestCase):
    def test_selection_and_safe_emission(self):
        self.assertEqual(strategy.profile(_MARKET, _HINT), "closure-price")
        self.assertEqual(strategy.profile(_JUMP, _HINT), "left-limit")
        self.assertFalse(strategy.applicable(_MARKET, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(_JUMP.replace("d.backward", "id"), _HINT))
        text = strategy.trial(_JUMP, dict(_HINT, feasible="#exit"), 2)
        self.assertIn("namespace Trial2", text)
        self.assertNotIn("#exit", text)
        with self.assertRaises(ValueError):
            strategy.trial(_JUMP, _HINT, index="0\n#exit")

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_separation_and_controls(self):
        modules = (*strategy.IMPORTS, "Mathlib.Data.Real.Archimedean", "PlanGraph", "GraphTransfer", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        prefix += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        compiler = kernel.basis.with_mathlib(LEAN)
        sold = "∀ c w t, 0 ≤ t ∧ t ≤ 1 → d.floor ≤ x.ask c w t"
        conflict = ("different", (1, 1, 0), None)
        no_conflict = ("unknown", (1, 1, None), None)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, rows, expected in (
                ("current", _JUMP, "∀ h, x.level h = 0", conflict),
                ("prior", _JUMP, "∀ h, d.prior x.level h = 0", no_conflict),
                ("positive price", _MARKET, sold, conflict),
                ("closure allowed", _MARKET, sold + " ∨ x.ask c w t = 0", no_conflict),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    source = prefix + ref + _SUB.replace("@rows@", rows) + strategy.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, source, 1), expected)


if __name__ == "__main__":
    unittest.main()
