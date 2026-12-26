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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open private WholeReference.anchor from WholeReference
namespace Grid
theorem noSwitch (a : Bool) : (if a then (1:ℝ) else 0) = 0 ↔ a = false := by
  cases a <;> norm_num

theorem same (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨balance,reserve,cap,last,ramp,window,flow,seg,nn,initial⟩
    refine ⟨fun g t => ⟨(nn g t).1,(nn g t).2.1⟩,seg,fun g t => (nn g t).2.2,balance,reserve,
      fun g i => (cap g i).1, fun g i h => ((cap g i).2 h).1, fun g i h => ((cap g i).2 h).2,
      last,?_,fun g i => (ramp g i).2.2,fun g i => ⟨(ramp g i).2.1,(ramp g i).1⟩,
      fun g t => (window g t).1,?_,flow none,fun c => flow (some c)⟩
    · intro g
      exact ⟨(noSwitch _).mpr (initial g).1,(noSwitch _).mpr (initial g).2⟩
    · intro g t a eq
      have u : a = WholeReference.anchor t (d.downTime g) := Fin.ext eq
      subst a
      exact (window g t).2
  · rintro ⟨nn,seg,prod,balance,reserve,long,shortA,shortB,last,initial,flip,ramp,up,down,normal,out⟩
    refine ⟨balance,reserve,fun g i => ⟨long g i,fun e => ⟨shortA g i e,shortB g i e⟩⟩,last,
      fun g i => ⟨(ramp g i).2,(ramp g i).1,flip g i⟩,?_,?_,seg,
      fun g t => ⟨(nn g t).1,(nn g t).2,prod g t⟩,
      fun g => ⟨(noSwitch _).mp (initial g).1,(noSwitch _).mp (initial g).2⟩⟩
    · intro g t
      exact ⟨up g t,down g t (WholeReference.anchor t (d.downTime g)) rfl⟩
    · intro c
      cases c with
      | none => exact normal
      | some i => exact out i
end Grid

theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(Grid.same p d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(Grid.same p d x).mpr h,rfl,rfl⟩
end
#print axioms Grid.same
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Grid.same
#check effective
