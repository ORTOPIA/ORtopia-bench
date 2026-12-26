-- counter
-- 外生延误可为负时，提交拒绝负常数，而原式未使用此拷贝。原稿业务可逆重编码另证。 并证可行集非空性分离。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,1,1⟩
def a : Table p := fun _ _ => 0
def z : Flight p → ℝ := fun _ => 0
def d : Input p := ⟨fun _ => ∅,fun _ => {0},fun _ => 0,id,fun _ => 0,fun _ => some (-1),
  z,z,z,z,z,z,z,z,a,fun _ _ => 1,fun _ _ => 1,a,a,a,a,fun _ _ => 0,fun _ => 0,0,0,0,0⟩
def x : Plan p := ⟨fun _ => 0,fun _ _ => false,a,fun _ _ => 1,a,z⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d]
  · dsimp only [model]
    norm_num [feasible,d,x,p,z,a,flag,swaps,ready,Flight,Fleet,Fin.forall_fin_one]
  · rintro ⟨y,h,e,v⟩
    have g := h.2.1 0 (-1) rfl
    norm_num at g
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · norm_num [model,p,d]
  · dsimp only [model]
    norm_num [feasible,d,x,p,z,a,flag,swaps,ready,Flight,Fleet,Fin.forall_fin_one]
  · rintro ⟨y,h⟩
    have g := h.2.1 0 (-1) rfl
    norm_num at g

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
