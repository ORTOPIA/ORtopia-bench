-- counter
-- 时间价值允许负数时，原式广义成本可为负，提交要求非负。 并证可行集非空性分离。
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
abbrev p : GParam := ⟨1,0,1,fun _ => 0,fun _ => 1,fun _ => false⟩
def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => [],
  fun _ => false,fun _ _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => -1,
  fun _ => 0,fun _ _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ => 2,fun _ => 3,fun _ => 1,0,0⟩
def x : Plan p := ⟨fun _ _ => false,fun _ _ => true,fun _ => false,fun _ => false,
   fun _ _ => 1,fun _ => 0,fun _ => 0,fun _ _ => 2,fun _ => 1,fun _ _ _ _ => 0⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · refine ⟨fun i => isEmptyElim i,?_⟩
    intro k
    refine ⟨fun i j _ => Subsingleton.elim _ _,?_,by norm_num [d],by norm_num [d],by simp [p]⟩
    intro as
    cases as with
    | nil => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => ⟨0,rfl⟩⟩
    | cons i _ => exact isEmptyElim i
  · dsimp only [model]
    norm_num [d,x,p,K,A,L,WholeReference.bit,IsEmpty.forall_iff]
  · rintro ⟨y,h,e,v⟩
    have g := (h.2.2.1 0 0).2
    norm_num [d,p] at g
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · refine ⟨fun i => isEmptyElim i,?_⟩
    intro k
    refine ⟨fun i j _ => Subsingleton.elim _ _,?_,by norm_num [d],by norm_num [d],by simp [p]⟩
    intro as
    cases as with
    | nil => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => ⟨0,rfl⟩⟩
    | cons i _ => exact isEmptyElim i
  · dsimp only [model]
    norm_num [d,x,p,K,A,L,WholeReference.bit,IsEmpty.forall_iff]
  · rintro ⟨y,h⟩
    have g := (h.2.2.1 0 0).2
    norm_num [d,p] at g

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
