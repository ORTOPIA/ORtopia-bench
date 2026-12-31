"""Check Transit graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_transit as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "feasible": ".active .assign .onboard .dwelling .travelling .idle .position .dwell"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x =>
    let boarding := fun b k i =>
      ∑ g, if d.origin g = i ∧ x.assign g = (b,k) then d.size g else 0
    let exiting := fun b k i =>
      ∑ g, if d.destination g = i ∧ x.assign g = (b,k) then d.size g else 0
    (∀ b k i, x.arrive b k i ≥ 0 ∧ x.depart b k i ≥ 0 ∧ x.load b k i ≥ 0 ∧ x.dwell b k i ≥ 0) ∧
    (∀ g, x.pickup g ≥ 0 ∧ x.dropoff g ≥ 0) ∧ x.waitBound ≥ 0 ∧
    (∀ g, (∑ b, ∑ k, if x.assign g = (b,k) then (1:ℝ) else 0) = 1) ∧
    (∀ g b (k : Trip p), let y : ℝ := if x.assign g = (b,k) then 1 else 0;
      y ≤ (if x.active b k then 1 else 0) ∧
      (d.onboard g = none ∧ d.state b ≠ .idle ∧ k.val = 0 ∧ d.origin g < d.position b → y = 0)) ∧
    (∀ g, d.onboard g ≠ none → d.onboard g = some (x.assign g)) ∧
    (∀ b (k l : Trip p), l.val = k.val + 1 → x.active b l = true → x.active b k = true) ∧
    (∀ b (k : Trip p), let q := d.state b = .idle ∨ k.val > 0;
      (¬q → (if x.active b k then (1:ℝ) else 0) = 1) ∧
      (q → (∑ g, if x.assign g = (b,k) then (1:ℝ) else 0) ≥ (if x.active b k then 1 else 0))) ∧
    (∀ g, if d.onboard g = none then x.pickup g ≥ d.requested g ∧
      x.pickup g - d.requested g ≤ x.waitBound else
        x.pickup g = d.historicalPickup g ∧ x.dropoff g ≥ d.now) ∧
    (∀ b (k : Trip p) (i : Stop p), d.state b = .idle ∧ k.val = 0 ∧ i.val = 0 →
      x.arrive b k i ≥ d.now ∧ x.arrive b k i ≥ d.history b (Fin.last _) + d.turnaround) ∧
    (∀ b (k : Trip p), k.val = 0 ∧ d.state b = .travelling →
      d.remaining b/d.fast b ≤ x.arrive b k (d.position b)-d.now ∧
      x.arrive b k (d.position b)-d.now ≤ d.remaining b/d.slow b) ∧
    (∀ b (k : Trip p), k.val = 0 ∧ d.state b = .dwelling →
      let i := d.position b
      x.arrive b k i = d.history b i ∧ d.now ≤ x.depart b k i ∧
      d.history b i + d.boardTime * boarding b k i ≤ x.depart b k i ∧
      d.history b i + d.exitTime * exiting b k i ≤ x.depart b k i ∧
      x.depart b k i ≤ d.history b i + d.maxDwell) ∧
    (∀ b (k : Trip p) (i : Stop p), i.val = 0 ∧ (d.state b = .idle ∨ k.val > 0) →
      let m := d.bigM * (1 - if x.active b k then 1 else 0)
      x.arrive b k i ≥ d.now - m ∧ x.arrive b k i ≤ d.now + d.window + m) ∧
    (∀ b (k l : Trip p) (i : Stop p), l.val = k.val+1 ∧ i.val = 0 →
      x.arrive b l i ≥ x.depart b k (Fin.last _) + d.turnaround) ∧
    (∀ b (k : Trip p) (i : Stop p), (d.state b = .idle ∨ k.val > 0 ∨
      (d.state b = .dwelling ∧ i > d.position b) ∨ (d.state b = .travelling ∧ i ≥ d.position b)) →
      let z := ∑ g, if d.onboard g = none ∧ d.origin g = i ∧ x.assign g = (b,k) then d.size g else 0
      x.depart b k i - x.arrive b k i = x.dwell b k i ∧ d.boardTime * z ≤ x.dwell b k i ∧
      d.exitTime * exiting b k i ≤ x.dwell b k i ∧
      x.dwell b k i ≤ d.bigM * (z + exiting b k i) ∧ x.dwell b k i ≤ d.maxDwell) ∧
    (∀ b (k : Trip p) (i j : Stop p), j.val = i.val+1 ∧
      (d.state b = .idle ∨ k.val > 0 ∨ i ≥ d.position b) →
      d.distance i / d.fast b ≤ x.arrive b k j - x.depart b k i ∧
      x.arrive b k j - x.depart b k i ≤ d.distance i / d.slow b) ∧
    (∀ b (k : Trip p) (i : Stop p),
      (i.val = 0 → x.load b k i = boarding b k i) ∧
      (i.val = p.extraStops → x.load b k i = 0) ∧
      (d.state b = .idle ∨ k.val > 0 ∨ i ≥ d.position b →
        0 ≤ x.load b k i ∧ x.load b k i ≤ d.capacity b)) ∧
    (∀ b k (j i : Stop p), j.val = i.val + 1 ∧ j.val < p.extraStops →
      x.load b k j - x.load b k i = boarding b k j - exiting b k j) ∧
    (∀ b (k : Trip p) (i : Stop p), d.state b = .idle ∨ k.val > 0 ∨ i ≥ d.position b →
      ∀ g, let y : ℝ := if x.assign g = (b,k) then 1 else 0;
        (d.onboard g = none →
          |x.pickup g-x.arrive b k i| ≤ d.bigM * (2-(if i = d.origin g then 1 else 0)-y)) ∧
        |x.dropoff g-x.arrive b k i| ≤ d.bigM * (2-(if i = d.destination g then 1 else 0)-y))
  observe := fun _ x => x
  value := (WholeReference.model p).value
  sense := .min
"""


class TransitTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03a_public_transit_shared_mobility"
                  / "Flexible-Shuttle-Bus-Scheduling_TRC_2022")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0270", LEAN, folder, core)
            for label, sub, expected in (
                    ("shuttle states", _SUB, "equivalent"),
                    ("dwell at current stop", _SUB.replace("i > d.position b", "i ≥ d.position b"), "unknown"),
                    ("shorter wait", _SUB.replace("d.now + d.window + m", "d.now + m"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
