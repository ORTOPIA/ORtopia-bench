-- counter
-- 公开域允许负缺货费用，参考可达 −1，提交目标必非负。非负费率另有正证。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.mass from WholeReference
namespace Small
abbrev p : GParam := ⟨0,1,0,0⟩
def d : Input p := ⟨fun _ => none,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ => 0,fun _ _ => 0,fun _ _ _ => 0,fun _ => -1,fun _ => 0,
  fun _ _ => 1,fun _ _ => 0⟩
def x : Plan p := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
   fun _ _ _ => 0,fun _ _ => 1,fun _ _ => false⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d,N,Fin.forall_fin_one]
  · dsimp only [model]
    norm_num [p,d,x,N,I,J,L,IsEmpty.forall_iff]
  · rintro ⟨y,h,e,v⟩
    have q : 0 ≤ y.2 0 := h.1.2.2.2 0
    dsimp only [submitted,model] at v
    norm_num [x,d,p,N,I,J,L,WholeReference.mass] at v
    have t := Finset.sum_nonneg (s:=Finset.univ) (f:=y.2) (fun i _ => show 0 ≤ y.2 i from h.1.2.2.2 i)
    rw [v] at t
    norm_num at t
theorem R14separation : (model p).accepts d ∧
    ((model p).feasible d x ∧ (model p).value d x = -1) ∧
    (∀ y, (submitted p).feasible d y → 0 ≤ (submitted p).value d y) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · norm_num [model,p,d,N,Fin.forall_fin_one]
  · dsimp only [model]
    norm_num [p,d,x,N,I,J,L,IsEmpty.forall_iff]
  · dsimp only [model]
    norm_num [x,d,p,N,I,J,L,WholeReference.mass]
  · intro y h
    dsimp only [submitted]
    exact Finset.sum_nonneg (fun i _=>ite_nonneg (h.1.2.2.2 i) le_rfl)
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
