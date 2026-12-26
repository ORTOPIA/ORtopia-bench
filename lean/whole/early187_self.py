"""P0154. Two trains with no self arcs; preserve even just the entry times.

A three-unit journey on each train with departure gap four and positive
headway, acceleration, safety, and braking parameters. The second exit
occurs seven ticks after the first entry while M = 6. The public reference
requires the corresponding lower indicator inequality, independently of
any next/lead bits, even if a decoder were allowed to change all of them.
The proof checks the submitted feasibility condition, not a hand-reduced
version of it. No assumption is added to the accepted input predicate.

The helper lemmas do not assume submission correctness. Each tactic branch
must establish every obligation before the kernel can return a verdict.
"""


_P0154_HELPERS = r"""
namespace Clocks154
open WholeReference
abbrev p : Parameter := ⟨2,1,fun _ => 0⟩
def d : Input p where
  path := fun _ _ => 0
  duration := fun _ _ => 3
  moving := fun _ => true
  through := fun _ => true
  length := fun _ => 2
  speedLimit := fun _ => 1
  accelerationMax := 1
  brakeMax := 1
  emergencyBrake := 1
  safety := 1
  minHeadway := 2
  maxHeadway := 4
  bigM := 6
  checkPair := fun i j _ _ => decide (i ≠ j)
def x : Plan p where
  enter := fun i t => 4*i.val + 3*t.val
  speed := fun _ _ => 0
  cruiseStart := fun i _ => 4*i.val + 1
  cruiseEnd := fun i _ => 4*i.val + 2
  cruiseSpeed := fun _ _ => 1
  acceleration := fun _ _ => 1
  braking := fun _ _ => -1
  leads := fun i j _ => decide (i.val < j.val)
  next := fun i j => decide (i.val < j.val)
theorem legal : (gold p).accepts d := by
  refine ⟨show (0:ℝ) < 1 by norm_num,?_⟩
  intro i j a b
  change decide (i ≠ j) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨h,⟨b,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,And.left⟩

/-- Even a decoder free to change every bit except the timetable fails here. -/
theorem obstruction (y : Plan p) (hy : (gold p).feasible d y)
    (same : y.enter = x.enter) : False := by
  have row := (hy.2.2.2 1 0 0 0 (by decide)).2.1
  simp only [same] at row
  norm_num [p,d,x,Fin.val_succ] at row
end Clocks154
open Clocks154
"""

_P0154_PROOF = r"""  | ortopia_try 2900000 =>
    apply Pilot.Finding.different
    intro h
    refine PlanGraph.candOnly (a:=gold p) (b:=submitted p) d x legal ?_ ?_ (h p)
    · simp only [submitted]
      refine ⟨⟨⟨7,?_⟩,?_⟩,?_⟩ <;>
        norm_num [p,d,x,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_two,
          Fin.sum_univ_one,Fin.val_succ,Fin.ext_iff]
      split
      · norm_num
      · rename_i hfalse
        exact False.elim (hfalse (by decide))
    · rintro ⟨y,hy,ho,_⟩
      change y = x at ho
      exact obstruction y hy (congrArg WholeReference.Plan.enter ho)
"""


def alternatives(pid):
    if pid == "P0154":
        return ("Mathlib.Tactic.NormNum",), _P0154_HELPERS, _P0154_PROOF
    return (), "", ""
