-- counter
-- 形式域允许负电量，提交强制非负，仅为原始接口反例。 并证可行集非空性分离。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,0,1⟩
def a : Node p → Node p → Bool := fun i j => decide (i=0 ∧ j=1)
def d : Input p := ⟨fun _=>false,a,fun _=>false,fun _=>0,fun _ _ _=>0,
  fun _ _ _=>0,fun _ _ _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _=>0,
  fun _=>-1,fun _=>1,fun _=>-1,fun _=>-1,fun _=>0,fun _=>0,fun _=>0,0,0⟩
def x : Plan p := fun _ => ⟨a,fun _=>false,fun _=>0,fun _ _=>0,
  fun _=>0,fun _=>-1,fun _=>0,fun _=>0⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,legal,p,d,depot,terminal,a,Node,Fin.forall_fin_succ,Fin.ext_iff]
  · dsimp only [model]
    norm_num [x,d,p,a,routeOk,chargeOk,chargeTime,inflow,outflow,bit,depot,terminal,
      Vehicle,Node,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff]
    decide
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have bb := (h.2.2.2.2.2.1 0 0).2.1
    norm_num [x] at bb
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · norm_num [model,legal,p,d,depot,terminal,a,Node,Fin.forall_fin_succ,Fin.ext_iff]
  · dsimp only [model]
    norm_num [x,d,p,a,routeOk,chargeOk,chargeTime,inflow,outflow,bit,depot,terminal,
      Vehicle,Node,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff]
    decide
  · rintro ⟨y,h⟩
    have bb := (h.2.2.2.2.2.1 0 0).2.1
    have j := (h.2.2.2.2.2.2.1 0).2.1
    rw [j] at bb
    norm_num [d] at bb

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
