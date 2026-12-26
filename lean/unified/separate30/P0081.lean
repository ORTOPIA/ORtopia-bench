import GraphTransfer
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

-- UNFOLD_PRIVATE
namespace TrialP0081
/- Two colocated requests form a zero-duration cycle without a vehicle.
   Recheck that the current constraints rule out that public itinerary. -/
abbrev par : GParam := ⟨2,1⟩
def d : GInput par := ⟨fun i => decide (i.val=1),fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 10,
  fun _ => 1,fun _ => 1,fun _ => 2,fun _ => 0,fun _ => 10,fun _ _ => 1,fun _ => 0,fun _ => 1,
  1,1,1,fun b => if b then 2 else 1,fun b => if b then 2 else 1⟩
def x : GPlan par := ⟨fun _ _ => false,fun _ _ => true,fun _ _ => false,
  fun _ => false,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 2,fun _ => 0,
  fun _ => 0,fun _ => 0⟩
theorem admitted : (model par).accepts d := by
  norm_num [model,d,par]

theorem send : ∀ i : R par, (Finset.filter (fun a : Pair par => a.val.1=i) Finset.univ).card = 1 := by decide
theorem recv : ∀ i : R par, (Finset.filter (fun a : Pair par => a.val.2=i) Finset.univ).card = 1 := by decide

theorem offered : (model par).feasible d x := by
  have maxd : Classical.epsilon (fun v : ℝ => (∃ i : R par, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v) = 10 := by
    have h : ∃ v : ℝ, (∃ i : R par, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v :=
      ⟨10,⟨0,rfl⟩,fun _ => le_rfl⟩
    exact (Classical.epsilon_spec h).1.choose_spec
  have h : True := trivial
  dsimp only [model]
  ortopia_open h [served,bit,maxDeadline]
  rw [maxd]
  norm_num [x,d,par,send,recv,Fin.sum_univ_one,Fin.sum_univ_two]

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  apply PlanGraph.refOnly (a:=model par) (b:=submitted par) d x admitted offered
  rintro ⟨y,hy,same,_⟩
  have s : (submitted par).observe d y = x := same
  have law : ∀ k : K par, ∀ S : R par → Prop, ∀ i : R par, S i →
      (∑ j, if S j then (if x.last k j then (1:ℝ) else 0) else 0) +
        (∑ a : Pair par, if S a.val.1 ∧ ¬ S a.val.2 then (if x.between k a then (1:ℝ) else 0) else 0)
          ≥ (if x.last k i then (1:ℝ) else 0) +
            (∑ a : Pair par, if a.val.1=i then (if x.between k a then (1:ℝ) else 0) else 0) := by
    rw [← s]
    first | exact hy.2.2.2.2.1 | ortopia_from hy
  have bad := law 0 (fun _ => True) 0 trivial
  norm_num [x,send] at bad
end TrialP0081
end
