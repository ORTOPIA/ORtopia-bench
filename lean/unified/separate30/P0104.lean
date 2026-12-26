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
namespace TrialP0104
/- An unavailable base generator still has a strictly positive setpoint.
   Only the online unit contributes to the nodal balance. -/
abbrev par : GParam := ⟨1,0,2,1⟩
def tariff : Tariff := ⟨(1,0),[]⟩
def d : GInput par := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => false,
  fun _ _ => false,fun g _ => decide (g.val=1),fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 0,fun _ _ => 1,
  fun _ _ q => if q then 0 else 1,fun _ _ => 9/10,fun _ _ => 11/10,
  fun _ => 9/10,fun _ => 11/10,fun _ => 1,fun _ => 2,fun _ => 0,fun _ => 1,
  fun _ => 1,fun _ => 0,fun _ => 2,fun _ => 2,fun _ => tariff,fun _ _ _ => tariff,fun _ _ => tariff⟩
def x : GPlan par := ⟨fun _ => 1,fun _ => 0,
  fun g k => if k.isSome ∧ g.val=0 then 0 else 1,fun _ _ => 0,fun _ _ => 1,
  fun _ _ => 0,fun _ _ _ _ => 0,fun _ _ => 0,fun _ _ _ _ => 0,
  fun g _ m => decide (g.val=1 ∧ m.val=0),fun _ => 1,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0⟩
theorem admitted : (model par).accepts d := by
  norm_num [model,d,par]

theorem offered : (model par).feasible d x := by
  have h : True := trivial
  dsimp only [model]
  ortopia_open h [electrical,nodal,responseModes,between,bit,cost]
  refine ⟨fun e => Fin.elim0 e,?_,?_⟩
  · intro k
    dsimp [G,par]
    norm_num [d,x,par,tariff,G,I,E,Fin.sum_univ_two,Fin.forall_fin_succ]
  · norm_num [d,x,par,tariff,G,I,K,Fin.forall_fin_succ,max_def,min_def]

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  apply PlanGraph.refOnly (a:=model par) (b:=submitted par) d x admitted offered
  rintro ⟨y,hy,same,_⟩
  change y = x at same
  subst y
  have rule : ∀ g k, ¬ d.generatorOnline g k = true → x.active g k = 0 ∧ x.reactive g k = 0 := by
    first | exact hy.2.2.2.1 | ortopia_from hy
  have h := (rule 0 none (by decide)).1
  norm_num [x] at h
end TrialP0104
end
