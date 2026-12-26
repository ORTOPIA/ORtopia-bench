-- counter
-- 宽接口未排除同点行程，参考净流量为1，提交把首末项相减为0。 并证可行集非空性分离。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.bit from WholeReference
namespace Small
abbrev p : GParam := ⟨1,0,1,0,fun _ => 0,fun _ => 0⟩
def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => false,
  fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 1,fun _ _ _ _ => false,
  fun _ _ => 0,fun _ _ => 0,0,fun _ _ => true,fun _ _ => true⟩
def x : Plan p := ⟨fun _ _ => false,fun _ _ _ => false,fun _ _ _ => false,
  fun _ => 0,fun _ _ => false,fun _ _ => false⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,Function.Injective,H,L,IsEmpty.forall_iff]
  · dsimp only [submitted]
    norm_num [p,d,x,IsEmpty.forall_iff]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have g := h.2.2.2.2.2.1 (.inl 0) 0
    norm_num [p,d,x,N,H,WholeReference.bit] at g
theorem R14separation : (model p).accepts d ∧
    (∃ z, (submitted p).feasible d z) ∧ ¬(∃ y, (model p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · norm_num [model,d,p,Function.Injective,H,L,IsEmpty.forall_iff]
  · dsimp only [submitted]
    norm_num [p,d,x,IsEmpty.forall_iff]
  · rintro ⟨y,h⟩
    have g := h.2.2.2.2.2.1 (.inl 0) 0
    norm_num [p,d,x,N,H,Fin.sum_univ_succ] at g

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
