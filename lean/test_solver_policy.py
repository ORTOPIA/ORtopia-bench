"""Regressions for split tie guards in nested policy choices."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_policy as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_REFERENCE = """
namespace WholeReference
abbrev Parameter := Unit
structure Input (_ : Parameter) where
  lo : ℝ
  hi : ℝ
  base : ℝ
  cap : ℝ
structure Plan (_ : Parameter) where
  credit : ℝ
  first : ℝ
  second : ℝ
def domain {p : Parameter} (d : Input p) (u v : ℝ) := d.lo ≤ u ∧ u ≤ d.hi ∧ 0 ≤ v
def profit {p : Parameter} (d : Input p) (r u v : ℝ) := u*v - (d.base-r)*v
def maximizing {p : Parameter} (d : Input p) (r u v : ℝ) :=
  domain d u v ∧ ∀ i j, domain d i j → profit d r i j ≤ profit d r u v
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => 0 ≤ x.credit ∧ x.credit*x.second ≤ d.cap ∧
    maximizing d x.credit x.first x.second ∧
    ∀ i j, maximizing d x.credit i j → x.first ≤ i ∧ (i = x.first → x.second ≤ j)
  observe := fun _ x => x
  value := fun _ x => x.second
  sense := .max
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
def gold := WholeReference.model
"""
_SUBMISSION = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x =>
    let score := fun u v => u*v + (x.credit-d.base)*v
    let best := score x.first x.second
    0 ≤ x.credit ∧ d.lo ≤ x.first ∧ x.first ≤ d.hi ∧ 0 ≤ x.second ∧
    x.credit*x.second ≤ d.cap ∧
    (∀ i, ∀ j, d.lo ≤ i ∧ i ≤ d.hi ∧ 0 ≤ j → score i j ≤ best) ∧
    (∀ i, ∀ j, d.lo ≤ i ∧ i ≤ d.hi ∧ 0 ≤ j ∧ score i j = best → x.first ≤ i) ∧
    (∀ j, 0 ≤ j ∧ score x.first j = best → x.second ≤ j)
  observe := fun _ x => x
  value := fun _ x => x.second
  sense := .max
"""
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": _SUBMISSION}


class PolicyTest(unittest.TestCase):
    def test_selection_and_isolation(self):
        self.assertTrue(strategy.applicable(_REFERENCE, _HINT))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, observe="(Prod.fst x)")))
        self.assertFalse(strategy.applicable(_REFERENCE, dict(_HINT, feasible="True")))
        wrapper = "noncomputable def model (p : Parameter) :=\n  Pricing.model .low"
        text = strategy.source(wrapper, dict(_HINT, feasible=_SUBMISSION + "\n#exit"))
        self.assertIn("Pricing.maximizing", text)
        self.assertNotIn("#exit", text)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_full_graph(self):
        modules = (*strategy.IMPORTS, "PlanGraph", "GraphTransfer", "Pilot")
        prefix = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        proof = strategy.source(_REFERENCE, _HINT)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, sub, expected in (
                ("split ties", _SUBMISSION, "equivalent"),
                ("reversed secondary", _SUBMISSION.replace("x.second ≤ j", "j ≤ x.second"), "unknown"),
                ("other objective", _SUBMISSION.replace("=> x.second\n", "=> x.first\n"), "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    source = prefix + _REFERENCE + sub + proof
                    self.assertEqual(kernel._proof_result(compiler, core, source, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
