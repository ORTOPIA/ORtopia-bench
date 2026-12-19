import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open WholeReference
open scoped BigOperators Classical
open private allowed bit cost validCost groupUse summed from WholeReference
namespace NativeInstallation
noncomputable section
abbrev par : Parameter := ⟨1,1,1,1,0,1,1,fun _=>0⟩
def demand (n : ℕ) : Demand par n :=
  ⟨fun _ _=>true,fun _ _=>true,fun _ _=>0,fun _=>0,fun _ _=>0⟩
def data : Input par where
  known := demand _
  future := fun _=>demand _
  member := fun _ _=>true
  limited := fun _ t=>decide (t.val=0)
  throughput := fun _ _=>0
  freeRows := fun _=>1
  capacity := fun _=>1
  inventory := fun _=>1
  buildCost := fun _=>0
  alpha := 0
def yes (b : Bool) : ℝ := if b then 1 else 0
def sol (b : Bool) : Plan par where
  build := fun _=>0
  known := ⟨fun _ _ t=>b && decide (t.val=1), fun _ _=>b⟩
  future := fun _=>⟨fun _ _ _=>false,fun _ _=>false⟩
  freeRows := fun _=>1-yes b
  inventory := fun _=>1-yes b
  throughput := fun _ _=>0
  scenarioCost := fun _=>0
  excess := fun _=>0
  threshold := 0
  tailCost := 0

theorem legalData : (model par).accepts data := by
  simp [model,par,data,demand,validCost]

theorem admitsBoth (b : Bool) : (model par).feasible data (sol b) := by
  unfold model
  cases b <;> norm_num [data,sol,par,allowed,summed,bit,groupUse,cost,demand,yes,Fin.sum_univ_two,Fin.sum_univ_one]

  have size : (Finset.univ.filter (fun x : T par=>x.val=1)).card=1 := by decide
  have none : (∑ x : T par, if x.val=0 then (if x.val=1 then (1:ℝ) else 0) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases h:x.val=0 <;> simp [h]
  rw [size,none]
  norm_num
  intro t
  constructor
  · intro h _; simp [h]
  · omega

theorem observedBoth (b : Bool) :
    (model par).observe data (sol b)=sol b ∧ (model par).value data (sol b)=0 := by
  unfold model
  cases b <;> norm_num [data,sol,par,allowed,summed,bit,groupUse,cost,demand,yes,Fin.sum_univ_two,Fin.sum_univ_one]

/-- The one-center, one-known-request late-date specialization of the submitted remaining_throughput row. -/
def lateRow (bound : ℝ) (x : Plan par) : Prop :=
  x.throughput 0 1 = bound - (if x.known.dock 0 0 1 then (1:ℝ) else 0)

theorem incompatible (bound : ℝ) : ¬(lateRow bound (sol false) ∧ lateRow bound (sol true)) := by
  intro h
  rcases h with ⟨lo,hi⟩
  norm_num [lateRow,sol,par] at lo hi
  linarith

theorem differentOnSupport (bound : ℝ) (native : Plan par → ℝ → Prop)
    (necessary : ∀ x v,native x v → lateRow bound x) :
    ∃ x : Plan par,(model par).feasible data x ∧ ¬native ((model par).observe data x) ((model par).value data x) := by
  by_cases h : native (sol false) 0
  · refine ⟨sol true,admitsBoth true,?_⟩
    rw [(observedBoth true).1,(observedBoth true).2]
    intro n;exact incompatible bound ⟨necessary _ _ h,necessary _ _ n⟩
  · exact ⟨sol false,admitsBoth false,by rwa [(observedBoth false).1,(observedBoth false).2]⟩

#print axioms differentOnSupport
#print axioms legalData
#print axioms admitsBoth
#print axioms observedBoth
#print axioms incompatible

end
end NativeInstallation
