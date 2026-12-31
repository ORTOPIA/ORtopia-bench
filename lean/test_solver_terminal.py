"""Timing separation for observed operations and projected scalar traces."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from whole import general_kernel as kernel, solver_terminal


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

_EDGE = """
namespace WholeReference
structure Parameter where
  jobs : Nat
  sites : Nat
abbrev Job (p : Parameter) := Fin p.jobs
abbrev Site (p : Parameter) := Fin p.sites
abbrev Arc (p : Parameter) := {e : Job p × Job p // e.1 < e.2}
structure Input (p : Parameter) where
  starts : Job p → ℝ
  finishes : Job p → ℝ
  setup : ℝ
structure Span (p : Parameter) where
  rest : Arc p → ℝ
structure Extra (p : Parameter) where
  flag : Job p → Bool
structure Schedule (p : Parameter) extends Span p where
  extra : Extra p
abbrev Plan (p : Parameter) := Site p → Span p
abbrev Decision (p : Parameter) := Site p → Schedule p
def feasible {p : Parameter} (d : Input p) (x : Decision p) :=
  ∀ s (a : Arc p), 0 ≤ d.starts a.val.2 - d.finishes a.val.1 - d.setup - (x s).rest a
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.setup
  feasible := feasible
  observe := fun _ x s => (x s).toSpan
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_LINK = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × Bool
  accepts := fun _ => True
  feasible := fun d y => ∀ s (a : WholeReference.Arc p),
    0 ≤ d.starts (Subtype.val a).2 - d.starts (Subtype.val a).1 - d.setup - (y.1 s).rest a
  observe := fun _ y => y.1
  value := fun _ _ => 0
  sense := .min
"""

_CLOCK = """
open scoped BigOperators
namespace WholeReference
structure Parameter where
  steps : Nat
abbrev Tick (p : Parameter) := Fin (p.steps+1)
abbrev Vec (n : Nat) := Fin n → ℝ
abbrev Mat (n : Nat) := Fin n → Fin n → ℝ
structure Input (p : Parameter) where
  shift : Nat
  lower : ℝ
  upper : ℝ
  weight : ℝ
  band : ℝ
  initial : Vec 2
  offset : Tick p → Vec 2
  noise : Tick p → Mat 2
abbrev Plan (p : Parameter) := Tick p → ℝ
structure Decision (p : Parameter) where
  control : Plan p
  state : Tick p → Vec 2
  mass : Tick p → Mat 2
def dot {n : Nat} (a b : Vec n) := ∑ i, a i * b i
def act {n : Nat} (a : Mat n) (b : Vec n) : Vec n := fun i => ∑ j, a i j * b j
def sym {n : Nat} (a : Mat n) := ∀ i j, a i j = a j i
def psd {n : Nat} (a : Mat n) := sym a ∧ ∀ z, 0 ≤ dot z (act a z)
def bordered (a : Mat 2) := ∀ i j, a i j = 0
def row {p : Parameter} (d : Input p) (x : Decision p) (t : Tick p) :=
  let z := x.state t
  let gap := fun (w : ℝ) (m : Mat 2) => Real.sqrt (w / (1-w) * m 0 0)
  let left := fun i j => x.mass t i j - if i = j then 1 else 0
  psd (x.mass t) ∧ bordered left ∧
    (d.lower ≤ (d.shift+t.val:Nat) → (d.shift+t.val:Nat) ≤ d.upper →
      gap d.weight (d.noise t) + z 0 - d.offset t 0 ≤ -d.band)
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.shift ∧ 0 < d.weight ∧ d.weight < 1 ∧ ∀ t, psd (d.noise t)
  feasible := fun d x => x.state 0 = d.initial ∧ ∀ t, row d x t
  observe := fun _ x => x.control
  value := fun _ _ => 0
  sense := .min
end WholeReference
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
def gold (p : GParam) := WholeReference.model p
"""

_WINDOW = """
def submitted (p : GParam) : ModelJudge.Model (GInput p) (WholeReference.Plan p) ℝ where
  Raw := fun _ => WholeReference.Plan p × (Nat → ℝ) × Bool
  accepts := fun _ => True
  feasible := fun d y => y.2.1 0 = d.initial 0 ∧
    ∀ t : WholeReference.Tick p, d.lower ≤ (t.val : ℝ) ∧ (t.val : ℝ) ≤ d.upper →
      y.2.1 t.val + Real.sqrt (d.noise t 0 0 * d.weight / (1-d.weight)) ≤ d.offset t 0 - d.band
  observe := fun _ y => y.1
  value := fun _ _ => 0
  sense := .min
"""


class SolverTerminalTest(unittest.TestCase):
    def test_timing_selector(self):
        for name, ref, sub in (("link-endpoint", _EDGE, _LINK), ("window-offset", _CLOCK, _WINDOW)):
            compiled = {"observe": "(Prod.fst x)", "feasible": sub + "\n#exit"}
            self.assertEqual(solver_terminal.profile(ref, compiled), name)
            self.assertNotIn("#exit", solver_terminal.trial(ref, compiled))
            self.assertFalse(solver_terminal.applicable(ref, dict(compiled, observe="x")))
            with self.assertRaises(ValueError):
                solver_terminal.trial(ref, compiled, -1)

    @unittest.skipUnless(LEAN, "requires Lean and mathlib 4.8.0")
    def test_audited_timing(self):
        modules = (*solver_terminal.IMPORTS, "Mathlib.Data.Real.Sqrt", "PlanGraph", "GraphTransfer", "Pilot")
        header = "".join(f"import {m}\n" for m in modules) + kernel.OPTIONS
        compiler = kernel.basis.with_mathlib(LEAN)
        fixed = _LINK.replace("d.starts (Subtype.val a).1", "d.finishes (Subtype.val a).1")
        shifted = _WINDOW.replace("(t.val : ℝ)", "((d.shift + t.val : Nat) : ℝ)")
        cases = (
            ("same endpoint twice", _EDGE, _LINK, "different"),
            ("both endpoints", _EDGE, fixed, "unknown"),
            ("missing clock offset", _CLOCK, _WINDOW, "different"),
            ("absolute clock", _CLOCK, shifted, "unknown"),
        )
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for name, ref, sub, status in cases:
                with self.subTest(name=name):
                    proof = solver_terminal.trial(ref, {"observe": "(Prod.fst x)", "feasible": sub})
                    result = kernel._proof_result(compiler, core, header + ref + sub + proof + "end\n", 1)
                    index = 0 if status == "different" else None
                    self.assertEqual(result, (status, (1, 1, index), None))


if __name__ == "__main__":
    unittest.main()
