import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open scoped BigOperators
namespace Dispatch57
open WholeReference
abbrev par : Parameter := ⟨1, fun _ => 1⟩
def d : Input par where
  prevOn := false
  initialOutput := 0
  upTime := 1
  downTime := 1
  low := 1
  high := 2
  normalRamp := 2
  switchRamp := 2
  fuelLimit := 2
  length := 1
  startupCost := 0
  shutdownCost := 0
  fixedCost := fun _ => 0
  price := fun _ => 3
  breakMW := fun _ k => if k.val = 0 then 0 else 1
  breakCost := fun _ k => if k.val = 0 then 0 else 1

def highOutput : Raw par := ⟨⟨fun _ => true, fun _ => true, fun _ => 2⟩,fun _ => 2⟩
def off : (submitted par).Raw d := (⟨fun _ => false, fun _ => false, fun _ => 0⟩,fun _ => 0)
theorem admitted : (gold par).accepts d ∧ 0 ≤ d.low ∧ d.low ≤ d.high := by
  refine ⟨⟨zero_lt_one, fun t => ⟨Nat.zero_lt_succ _, fun k => ?_⟩⟩,zero_le_one,by norm_num [d]⟩
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  simp [d,hk]

theorem onFeasible : (gold par).feasible d highOutput := by
  constructor
  · change (∑ _ : Fin 1, (2:ℝ)) ≤ 2
    simp
  · intro t
    have ht : t = (0 : Fin 1) := Fin.eq_zero t
    subst t
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,2,?_,?_⟩
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 1 then (1:ℝ) else 0) ≤ 1
      simp [Fin.sum_univ_one]
    · change (∑ j : Fin 1, if j.val ≤ 0 ∧ (0 : Nat) < j.val + 1 then (1:ℝ) else 0) ≤ 1-0
      simp [Fin.sum_univ_one]
    · change (1:ℝ) - 0 ≤ 1
      norm_num
    · change (1:ℝ) * 1 ≤ 2
      norm_num
    · change (2:ℝ) ≤ 2 * 1
      norm_num
    · change (2:ℝ) - 0 ≤ 2*0 + 2*(1-0)
      norm_num
    · change (0:ℝ) - 2 ≤ 2*1 + 2*(1-1)
      norm_num
    · change (0:ℝ) ≤ 2
      norm_num
    · change (0:ℝ) ≤ 2
      norm_num
    · refine ⟨(0:Fin 1), 2, .inl rfl, .inl rfl, ?_, ?_⟩ <;> norm_num [d,highOutput]
    · change (2:ℝ) = 1 * 2
      norm_num
theorem onCost : (gold par).value d highOutput = -4 := by
  change (∑ _ : Fin 1, ((2:ℝ)+0*1+0*1+0*(0-1+1)-3*2)) = -4
  norm_num [Fin.sum_univ_one]

theorem offFeasible : (submitted par).feasible d off := by
  simp only [submitted]
  norm_num [par,off,d,Fin.sum_univ_one]


theorem minimumBound (y : (submitted par).Raw d) (hy : (submitted par).feasible d y) :
    -3 ≤ (submitted par).value d y := by
  have c := (hy.1 0).2
  obtain ⟨k,_,hk,_⟩ := hy.2.2.2.2.2.2.2.2 (0 : Fin 1)
  have hv : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  simp [d,hv] at hk
  simp only [submitted]
  simp [par,d,Fin.sum_univ_one]
  linarith
end Dispatch57
open Dispatch57

theorem effective : ¬ PlanGraph.Equivalent (gold par) (submitted par) := by
  apply PlanGraph.refOnly (a := gold par) (b := submitted par) d highOutput admitted.1 onFeasible
  rintro ⟨y,hy,_,h⟩
  have z := minimumBound y hy
  rw [h,onCost] at z
  norm_num at z
end
#print axioms Dispatch57.offFeasible
#print axioms Dispatch57.onCost
#print axioms Dispatch57.minimumBound
#print axioms effective



open Dispatch57
theorem referenceGap :
    (gold par).sense = .min ∧ (submitted par).sense = .min ∧
    (gold par).accepts d ∧ (gold par).feasible d highOutput ∧
    ∀ y, (submitted par).feasible d y →
      (gold par).value d highOutput < (submitted par).value d y := by
  refine ⟨rfl,rfl,admitted.1,onFeasible,?_⟩
  intro y hy
  rw [onCost]
  exact lt_of_lt_of_le (by norm_num) (minimumBound y hy)
#print axioms referenceGap
theorem checkedDifference : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) :=
  fun h => effective (h par)
#print axioms checkedDifference
