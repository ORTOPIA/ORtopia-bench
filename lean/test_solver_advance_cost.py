"""Check AdvanceCost graph transfer and mutated controls."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_advance_cost as strategy, solver_search


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "x", "value": ".forecastInterval .observed .forecast .pickup .delivery .pending List.foldr"}
_SUB = """
open WholeReference
open scoped BigOperators
abbrev GParam := Parameter
abbrev GInput := Input
abbrev GPlan := Plan
abbrev GValue := Value
private abbrev S := Nat × ℝ × ℝ × Int × ℝ × ℝ × Int × Nat × Bool
private abbrev T := Nat × ℝ × ℝ × Int × Bool × ℝ × ℝ × ℝ × Nat

def submitted (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => x.current.pickup < x.current.delivery
  observe := fun _ x => x
  value := fun d x =>
    let alpha := d.alpha
    let delay := d.forecastInterval
    let pick : Stop p := ⟨d.observed.person,true,d.observed.origin⟩
    let drop : Stop p := ⟨d.observed.person,false,d.observed.destination⟩
    let roll := fun (l : List (Stop p)) (o : ℝ) (b : Int) (v : ℝ) (i j : Nat) (u w : Stop p) =>
      let step := fun (s : Stop p) (z : S) =>
        let len := |s.position-z.2.1| / v
        let t := z.2.2.1 + len
        let n := z.2.2.2.1 + if s.pickup then 1 else -1
        let cost := z.2.2.2.2.1 + len * ((z.2.2.2.1:ℝ)+1) + alpha*t
        ((z.1+1,s.position,t,n,cost,s.position,n,0,decide (delay<t)) : S)
      let fold := fun (s : Stop p) (f : S → S) (z : S) => f (step s z)
      let z := l.foldr fold id (1,o,0,b,0,o,b,0,false)
      let a := if z.1 = i then step u z else z
      let r := if a.1 = j then step w a else a
      ((r.2.1,r.2.2.2.1,0,r.2.2.2.2.1) : ℝ × Int × Nat × ℝ)
    let afterCost := fun (l : List (Stop p)) (o : ℝ) (b : Int) (v : ℝ) (i j : Nat) (u w : Stop p)
        (y : ℝ) (k n : Nat) (f g : Stop p) =>
      let charge := fun (s : Stop p) (z : T) =>
        let r := z.2.2.2.1 + if s.pickup then 1 else -1
        let t := |z.2.2.2.2.2.1 - s.position| / v
        ((z.1,z.2.1,z.2.2.1,r,false,s.position,t,t,z.2.2.2.2.2.2.2.2+1) : T)
      let extend := fun (s : Stop p) (z : T) => charge s z
      let pass := fun (s : Stop p) (z : T) =>
        let time := z.2.2.1 + |z.2.1 - s.position| / v
        let r := z.2.2.2.1 + if s.pickup then 1 else -1
        if time ≤ delay then ((z.1+1,s.position,time,r,false,y,0,0,1) : T) else extend s z
      let fold := fun (s : Stop p) (f : T → T) (z : T) => f (pass s z)
      let z := l.foldr fold id (1,o,0,b,false,y,0,0,1)
      let a := if z.1 = i then pass u z else z
      let c := if a.1 = j then pass w a else a
      let e := if c.2.2.2.2.2.2.2.2 = k then charge f c else c
      let r := if e.2.2.2.2.2.2.2.2 = n then charge g e else e
      r.2.2.2.2.2.2.2.1
    let a := x.current
    let h := d.initial a.vehicle
    let r := roll h.pending h.position h.aboard.card (d.speed a.vehicle) a.pickup a.delivery pick drop
    let cost := afterCost h.pending h.position h.aboard.card (d.speed a.vehicle) a.pickup a.delivery pick drop r.1
    r.2.2.2 + (∑ j, cost (x.next j).pickup (x.next j).delivery
      ⟨(d.forecast j).person,true,(d.forecast j).origin⟩
      ⟨(d.forecast j).person,false,(d.forecast j).destination⟩) - cost 0 0 pick drop
  sense := .min
"""


class AdvanceCostTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_transfer_and_controls(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/03a_public_transit_shared_mobility"
                  / "Hybrid-Adaptive-Pickup-And-Delivery-Control_TS_2009")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(strategy.applicable(ref, _HINT))
        self.assertFalse(strategy.applicable(ref, dict(_HINT, observe="other")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0483", LEAN, folder, core)
            for label, sub, expected in (
                    ("first leg charged", _SUB, "different"),
                    ("remaining only", _SUB.replace("r.2.2.2 + (∑", "0 + (∑"), "unknown"),
                    ("changed dynamics", _SUB.replace("len *", "2*len *"), "unknown")):
                with self.subTest(label=label), proof_limits.proof_window():
                    src = solver_search._header(header + sub, strategy.IMPORTS) + strategy.source(ref, _HINT)
                    self.assertEqual(kernel._proof_result(compiler, core, src), (expected, None, None))


if __name__ == "__main__":
    unittest.main()
