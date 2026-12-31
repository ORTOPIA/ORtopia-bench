"""Check recursive-sum transfers against independently changed rows and costs."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_search, solver_totals as strategy


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_MEAN = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  sense := .max
  observe := fun _ x => x
  feasible := fun d x =>
    (∀ i a, 0 ≤ x i a) ∧ (∀ i a, x i a ≤ 1) ∧
    (∀ g a, d.low g a ≤ ∑ k, x (d.member g k) a) ∧
    (∀ g a, (∑ k, x (d.member g k) a) ≤ d.high g a) ∧
    (∀ g, d.lower g ≤ ∑ k, ∑ a, d.resource (d.member g k) a * x (d.member g k) a) ∧
    (∀ g, (∑ k, ∑ a, d.resource (d.member g k) a * x (d.member g k) a) ≤ d.upper g) ∧
    (∀ g h, g ≠ h → ∀ a,
      (∑ k, x (d.member g k) a) / (d.size g : ℝ) ≤
      d.multiple g h a * ((∑ k, x (d.member h k) a) / (d.size h : ℝ)) + d.tolerance g h a) ∧
    (∀ g h, g ≠ h →
      (∑ k, ∑ a, d.effect (d.member g k) a * x (d.member g k) a) / (d.size g : ℝ) ≤
      d.ratio g h * ((∑ k, ∑ a, d.effect (d.member h k) a * x (d.member h k) a) /
        (d.size h : ℝ)) + d.slack g h) ∧
    (∀ i, (∑ a, x i a) ≤ d.budget i)
  value := fun d x => ∑ i, ∑ a, d.gain i a * x i a
"""
_COST = """
open scoped BigOperators
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  sense := .min
  observe := fun _ x => x
  feasible := fun d x =>
    (∀ i, (∑ k, (if x.assignment i k then 1 else 0 : ℝ)) = 1) ∧
    (∀ i k, (if x.assignment i k then 1 else 0 : ℝ) ≤ if x.assignment (d.node k) k then 1 else 0) ∧
    (∀ k, (∑ i, d.origin i * (if x.assignment i k then 1 else 0)) ≤
      d.capacity k * (if x.assignment (d.node k) k then 1 else 0)) ∧
    (∀ k l, k ≠ l → (∑ t, (if x.service k l t then 1 else 0 : ℝ)) ≥
      (if x.assignment (d.node k) k then 1 else 0) +
      (if x.assignment (d.node l) l then 1 else 0) - 1) ∧
    (∀ i k, (∑ t, ∑ l, x.flow i k l t) = d.origin i * (if x.assignment i k then 1 else 0)) ∧
    (∀ i k, (∑ t, ∑ l, x.flow i l k t) = ∑ j, d.demand i j * (if x.assignment j k then 1 else 0)) ∧
    (∀ t k l, k ≠ l → (∑ i, x.flow i k l t) ≤ d.upper k l t * (if x.service k l t then 1 else 0)) ∧
    (∀ i k l t, x.flow i k l t ≥ 0)
  value := fun d x =>
    (∑ k, d.fixed k * (if x.assignment (d.node k) k then 1 else 0)) +
    (∑ i, ∑ k, d.assignCost i k * (if x.assignment i k then 1 else 0)) +
    (∑ k, ∑ l, ∑ t, d.dist k l * (d.beta k l t * (if x.service k l t then 1 else 0))) +
    (∑ i, ∑ k, ∑ l, ∑ t, d.dist k l * (d.alpha k l t * x.flow i k l t))
"""


@unittest.skipUnless(LEAN, "requires Lean and mathlib")
class TotalTests(unittest.TestCase):
    def check_transfer(self, pid, path, sub, altered_row, altered_cost):
        folder = kernel.basis.LEAN.parent / "optimization_problem_sets" / path
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        hint = {"observe": "x", "feasible": sub, "value": "∑"}
        self.assertTrue(strategy.applicable(ref, hint))
        self.assertFalse(strategy.applicable(ref, dict(hint, observe="x.1")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner(pid, LEAN, folder, core)
            for label, body, verdict in (("original", sub, "equivalent"),
                                         ("row", sub.replace(*altered_row), "unknown"),
                                         ("cost", sub.replace(*altered_cost), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + body, strategy.IMPORTS) + strategy.source(ref, hint)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (verdict, None, None))

    def test_means(self):
        self.check_transfer("P0045", "08_finance_business/Constrained-Targeted-Marketing-Allocation_MktSci(UTD-24)_2025",
                            _MEAN, ("d.size g", "d.size h"), ("d.gain", "d.effect"))

    def test_reordered_sums(self):
        self.check_transfer("P0063", "01b_warehousing_supply_chain_planning/"
                            "Capacitated-Freight-Hub-Network-Design_OR(UTD-24)_2022",
                            _COST, ("k ≠ l →", "k = l →"), ("d.alpha", "d.beta"))


if __name__ == "__main__":
    unittest.main()
