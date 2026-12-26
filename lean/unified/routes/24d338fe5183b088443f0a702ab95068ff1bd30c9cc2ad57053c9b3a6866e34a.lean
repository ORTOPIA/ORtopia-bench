-- counter
-- 原图存在虚拟起点差异。另证正数参数下，一位机器人拣一件货，服务时间 2 超过服务 M=1，原式自比较约束导致无解，提交有解。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,0,0,0,0⟩
def d : Input p := ⟨1,fun _ _=>0,fun _ _=>0,fun _=>0,fun _=>0,1,1,
  fun _ _=>0,fun _ _=>0,fun _ _=>0,fun _ _=>0,1,1,1,fun _ _=>1,fun _ _=>1,fun _=>1,1,fun _ _=>false,fun _ _=>false⟩
def r : Path 0 := ⟨fun i j => decide (i=first 0 ∧ j=last 0),fun j => if j=first 0 then 0 else 1⟩
def u : Plan p := ⟨fun _=>0,fun _ _=>false,fun _ _=>false,fun _ _ _=>0,fun _ _ _=>false,fun _=>r,fun _=>r,Fin.elim0,fun _ _=>1,fun _ _=>0,fun _ _=>0⟩
def x : Plan p × ℝ := (u,1)
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p]
  · dsimp only [model]
    norm_num [p,d,x,u,r,assignmentOk,timing,pathOk,bit,first,last,Node,Fin.forall_fin_succ,
      Fin.sum_univ_succ,IsEmpty.forall_iff,Robot,Shelf,Picker,Order,Product,Fin.ext_iff]
    decide
  · rintro ⟨y,h,e,v⟩
    change y = u at e
    subst y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ra,_⟩ := h
    have er := ra 0 (first 0)
    norm_num [p,first,u] at er
namespace TCase
abbrev p₁ : GParam := ⟨1,1,1,1,1⟩
def d₁ : Input p₁ := ⟨1,fun _ _=>1,fun _ _=>1,fun _=>1,fun _=>1,1,1,
  fun _ _=>0,fun _ _=>0,fun _ _=>0,fun _ _=>0,2,3,3,fun _ _=>3,fun _ _=>3,fun _=>3,1,
  fun _ _=>false,fun _ _=>false⟩
def d₂ : Input p₁ := {d₁ with serviceM:=2}
def rt : Path 1 := ⟨fun i j => decide ((i.val=1 ∧ j.val=0) ∨ (i.val=0 ∧ j.val=2)),
  fun j => if j.val=1 then 0 else if j.val=0 then 1 else 2⟩
def u₁ : Plan p₁ := ⟨fun _=>0,fun _ _=>true,fun _ _=>true,fun _ _ _=>1,fun _ _ _=>true,
  fun _=>rt,fun _=>rt,fun _=>rt,fun _ j=>if j.val=2 then 2 else 0,
  fun _ j=>if j.val=2 then 2 else 0,fun _ _=>0⟩
lemma path : pathOk rt (fun _=>true) 3 := by
  norm_num [rt,pathOk,bit,first,last,Node,actual,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff]
  all_goals decide
lemma yes : (model p₁).feasible d₂ (u₁,(2:ℝ)) := by
  refine ⟨?_,?_,fun _=>path,fun _=>path,fun _=>path,?_,⟨0,by norm_num [u₁,p₁,last]⟩⟩
  all_goals norm_num [assignmentOk,timing,duration,actual,bit,p₁,d₂,d₁,u₁,rt,first,last,
    Robot,Picker,Shelf,WholeReference.Order,Product,Node,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.ext_iff,Finset.filter_singleton]
end TCase
open TCase
theorem R14separation : (model p₁).accepts d₁ ∧
    (∃ a, (submitted p₁).feasible d₁ a) ∧ ¬(∃ b, (model p₁).feasible d₁ b) := by
  refine ⟨by norm_num [model,p₁],⟨Routes.repack u₁,?_⟩,?_⟩
  · have f := (Routes.forward (d:=d₂) (by norm_num [d₂,d₁]) (by norm_num [d₂,d₁]) yes).1
    obtain ⟨a,b,c,q,e,g,l,m,h,i,j,k,n,o,p,r,t,u,v,w,aa,ab,ac,ad,ae,af,ag,_,ah,ai⟩ := f
    exact ⟨a,b,c,q,e,g,l,m,h,i,j,k,n,o,p,r,t,u,v,w,aa,ab,ac,ad,ae,af,ag,
      fun _ _ _ e=>False.elim (e (Subsingleton.elim _ _)),ah,ai⟩
  · rintro ⟨b,h⟩
    have q := ((h.1.2.2.1 0 0).2 0).2.1
    have n := h.1.2.2.2.1 0 0
    have t := Routes.diagonalNeeded (d:=d₁) h 0 0
    have e : b.1.assignment 0 = 0 := Subsingleton.elim _ _
    norm_num [p₁,d₁,duration,Product,Robot,Shelf,WholeReference.Order,Fin.sum_univ_succ,bit,e,
      Finset.filter_singleton] at q n t
    split at q <;> simp_all <;> linarith
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
