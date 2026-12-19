import WholeReference
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators Classical
open private accepted bit pair horizon from WholeReference
namespace NativeIdle
noncomputable section
abbrev par : Parameter := ⟨0,0,1,1⟩
def input : Input par := ⟨Fin.elim0,fun _=>false,fun _=>0,fun _=>0,fun _=>0,
  fun _=>0,fun _=>0,fun _=>1,fun _=>1,fun _=>1,fun _ _ _=>0,fun _ _=>0,fun _ _=>0,fun _=>0⟩
def plan : Plan par := ⟨fun _=>false,fun _ i j=>decide (i=none ∧ j=none),fun _ _ _=>false,
  fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0⟩
theorem referenceInput : (model par).accepts input := by
  unfold model
  norm_num [input,par]
theorem referenceIdle : (model par).feasible input plan := by
  unfold model
  norm_num [input,plan,par,bit,accepted,pair,horizon,Fintype.sum_option]
  rfl
theorem idleValue : (model par).value input plan=0 := by
  unfold model
  simp [input,plan,par]

/-- With empty order and job sets the native input predicates for orders, jobs,
    relay pairs, deadhead and approach costs are vacuous. Only the courier and
    drone release/rate bounds and the zero empty horizon remain. E_idle is free. -/
def emptyInput (_permitted : Bool) (cr cc dr dc h : ℝ) :=
  0≤cr ∧ 0≤cc ∧ 0≤dr ∧ 0≤dc ∧ h=0
theorem nativeInput : emptyInput false 0 0 0 0 0 := by norm_num [emptyInput]
/-- These two rows are necessary for any submitted schedule for the only courier. -/
def idleRows (permitted : Bool) (idle : ℝ) (firstJob : Fin 0 → ℝ) :=
  (if permitted then idle=0 ∨ idle=1 else idle=0) ∧ idle+(∑ j,firstJob j)=1

theorem noSchedule (idle : ℝ) (firstJob : Fin 0 → ℝ) : ¬idleRows false idle firstJob := by
  simp [idleRows]
  intro h;rw [h];norm_num

theorem differentOnSupport : (model par).accepts input ∧ (model par).feasible input plan ∧
  (model par).value input plan=0 ∧ emptyInput false 0 0 0 0 0 ∧
  ¬∃ w : ℝ,∃ x : Fin 0→ℝ,idleRows false w x :=
  ⟨referenceInput,referenceIdle,idleValue,nativeInput,by rintro ⟨w,x,h⟩;exact noSchedule w x h⟩
#print axioms differentOnSupport
#print axioms referenceIdle
#print axioms nativeInput
#print axioms noSchedule
end
end NativeIdle
