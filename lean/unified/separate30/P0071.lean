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
namespace TrialP0071
/- Under the public stage-indexed interface O-A-B-A-D permits two
   distinct visit records for A. Only a current submission that entails
   a shared record (or rejects this plan) can be separated here. -/
abbrev par : GParam := ⟨1,2,2,5,fun _ => 3⟩
def d : GInput par := ⟨fun _ => 0,fun _ => 1,fun _ i => if i.val=1 then 1 else 0,
  fun _ _ => false,fun _ j => if j.val=3 then 2 else (j.val:ℤ)+1,
  fun _ j => if j.val=1 then 4 else (j.val:ℤ)+1,fun _ _ => 1,fun _ => 0,
  fun _ => 1,fun _ => 5,fun _ => 1,fun _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1⟩
def x : GPlan par := fun _ j t => decide ((j.val:ℤ)+1 ≤ t)
theorem admitted : (model par).accepts d := by
  dsimp only [model]
  decide

theorem offered : (model par).feasible d x := by
  have h : True := trivial
  dsimp only [model]
  ortopia_open h [inWindow,change,tick,lastStage,bit]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro f j t
    simp [x,d] <;> split_ifs <;> omega
  · decide
  · decide
  · decide
  · intro f i t _
    simp [x,d] <;> split_ifs <;> omega
  · intro f g t a
    cases a
  · intro f j t _
    simp [x,d] <;> split_ifs <;> omega

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  apply PlanGraph.refOnly (a:=model par) (b:=submitted par) d x admitted offered
  rintro ⟨y,hy,same,_⟩
  have s : (submitted par).observe d y = x := same
  have law : ∀ (f : F par) (i j : Fin (par.intermediate f)), d.sector f i = d.sector f j →
        ∀ t, x f i.succ.castSucc t = x f j.succ.castSucc t := by
    rw [← s]
    first | exact hy | exact hy.1 | exact hy.2 | ortopia_from hy
  have bad := law 0 0 2 rfl 2
  cases bad
end TrialP0071
end
