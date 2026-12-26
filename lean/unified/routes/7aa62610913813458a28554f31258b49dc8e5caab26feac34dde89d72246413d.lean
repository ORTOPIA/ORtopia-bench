-- counter
-- 参考只统计母线上已接入相的需求，提交遍历所有相。形式输入未将未接入相的填充值限定为零。 并证可行集非空性分离。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,0,1,0,0,1,0,1⟩
def d : Input p := ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>0,0,∅,
  fun _=>0,fun _=>0,fun _=>0,fun _=>false,fun _=>false,fun _=>false,fun _=>false,
  fun _=>false,fun _=>false,fun _ _=>false,fun _=>false,fun _=>∅,fun _=>∅,fun _=>∅,fun _=>∅,
  fun _=>0,fun _=>0,fun _=>0,fun _=>0,fun _ _ _=>0,fun _ _ _=>1,0,1,fun _ _=>0,
  fun _=>0,fun _=>0,fun _ _=>0,fun _ _=>1,fun _ _ _=>0,fun _ _ _=>0,Real.sqrt 3,1,0⟩
def z : State p := ⟨fun _=>false,fun _=>false,fun _=>false,fun _=>false,fun _=>false,
  fun _=>false,fun _ _=>false,fun _ _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _ _=>0,fun _=>0,fun _=>0⟩
def x : Decision p := ⟨⟨fun _=>false,fun _=>false,fun _=>false,fun _=>false⟩,fun _=>z⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,polygonData,Real.sq_sqrt,Real.sqrt_nonneg,Line,Gen,IsEmpty.forall_iff]
  · dsimp only [model]
    norm_num [p,d,x,z,asset,powerBalance,WholeReference.control,topology,physics,box,bit,
      Line,Gen,Wire,Bus,Comm,Edge,IsEmpty.forall_iff,Fin.sum_univ_succ]
  · rintro ⟨y,h,e,v⟩
    obtain ⟨_,_,_,_,_,_,_,_,off,_,_,svc,_⟩ := h
    have k := (((off 0 0 false).1 0) (by simp [d])).1
    have a := (svc 0 0 false).2
    norm_num [p,d,Fin.sum_univ_succ,k] at a
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · norm_num [model,d,p,polygonData,Real.sq_sqrt,Real.sqrt_nonneg,Line,Gen,IsEmpty.forall_iff]
  · dsimp only [model]
    norm_num [p,d,x,z,asset,powerBalance,WholeReference.control,topology,physics,box,bit,
      Line,Gen,Wire,Bus,Comm,Edge,IsEmpty.forall_iff,Fin.sum_univ_succ]
  · rintro ⟨y,h⟩
    obtain ⟨_,_,_,_,_,_,_,_,off,_,_,svc,_⟩ := h
    have k := (((off 0 0 false).1 0) (by simp [d])).1
    have a := (svc 0 0 false).2
    norm_num [p,d,Fin.sum_univ_succ,k] at a

end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
