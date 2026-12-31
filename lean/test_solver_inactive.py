"""Check that a missing inactive branch is distinguishable by Lean."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_inactive as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"raw_type": "(GPlan p)", "observe": "x", "feasible": "voltageDeviation"}
_ALIASES = """
open WholeReference
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
"""
_PROBE = """
def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := (model p).accepts
  feasible := fun d x =>
    ∀ n k, (∃ g, d.genBus g = n ∧ d.onlineGen g k = true) →
      ∀ q, x.voltageDeviation n k q = 0
  observe := fun _ x => x
  value := (model p).value
  sense := .min
"""
_SHAPE = """
structure Parameter where
  stations : Nat
  units : Nat
  edges : Nat
  days : Nat
abbrev N (p : Parameter) := Fin p.stations
abbrev G (p : Parameter) := Fin p.units
abbrev K (p : Parameter) := Fin p.days
structure Input (p : Parameter) where
  source : N p
  station : G p → N p
  enabled : G p → K p → Bool
  fee : N p → Bool → ℝ → ℝ
structure Plan (p : Parameter) where
  diff : N p → K p → Bool → ℝ
  adjustment : G p → K p → Bool → ℝ
def controls := ∀ n k, (¬∃ g, d.enabled g k) → ∀ b, x.diff n k b = 0
def costs := ∀ n q, let f := d.fee n q
  convexOn (fun _ => True) f
"""


class InactiveTests(unittest.TestCase):
    def test_axes_and_isolation(self):
        hint = dict(_HINT, feasible="diff\n#exit")
        self.assertTrue(strategy.applicable(_SHAPE, hint))
        self.assertFalse(strategy.applicable(_SHAPE.replace("¬∃", "∃"), hint))
        self.assertFalse(strategy.applicable(_SHAPE, dict(hint, observe="x.1")))
        source = strategy.source(_SHAPE, hint)
        self.assertIn("⟨1, 1, 0, 1⟩", source)
        self.assertIn("⟨fun _ _ sign => if sign then 1 else 0, fun _ _ _ => 0⟩", source)
        self.assertNotIn("#exit", source)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_graph(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/07_energy_infrastructure"
                  / "AC-Grid-Contingency-Dispatch_OR(UTD-24)_2023")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        proof = strategy.source(ref, _HINT)
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0438", LEAN, folder, core)
            for name, sub, expected in (
                ("missing inactive row", _PROBE, "different"),
                ("zero on inactive", _PROBE.replace("(∃ g,", "(¬∃ g,"), "unknown"),
                ("full reference", "def submitted := WholeReference.model\n", "unknown"),
            ):
                with self.subTest(name=name), proof_limits.proof_window():
                    src = solver_search._header(header + _ALIASES + sub, strategy.IMPORTS) + proof
                    self.assertEqual(kernel._proof_result(compiler, core, src, 0), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
