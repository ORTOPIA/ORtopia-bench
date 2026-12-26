-- counter
-- 正数 M=4、两名乘客、一个实际车次。未使用的直返弧时间为 5，参考在虚拟趟强制所有时间差为零导致不可行，冻结提交有解。保留原始边界反例。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,0,1,0⟩
def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
  fun _ _ => 0,fun _ => false,1,1,0,1,1,1,1,1,1,0,0,fun _ => 0⟩
def x : Decision p := {idle d (fun _ => false) with waitTime := fun _ _ => 2}
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d,Function.Injective,Depot,Fin.forall_fin_one]
  · have f := idleGold d (by norm_num [gold,model,p,d,Function.Injective,Depot,Fin.forall_fin_one])
      (by norm_num [d]) (by norm_num [soc,d]) rfl rfl (fun _ => false)
    refine ⟨f.1,f.2.1,?_,?_⟩
    · intro k i
      have he : i.val=0 := by have := i.isLt;exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ this)
      have u := (f.2.2.1 k i).2
      refine ⟨(f.2.2.1 k i).1,u.1,by norm_num [x],u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,
       u.2.2.2.2.2.1,fun g => (g he).elim,u.2.2.2.2.2.2.2⟩
    · intro k i j h
      have u := j.isLt
      change j.val < 1 at u
      omega
  · rintro ⟨y,h,e,v⟩
    change y.1 = x.toPlan at e
    have g := (h.2.2.2.2.2.2.2.2.2.2.2.1 0 0).2
    rw [e] at g
    norm_num [d,x] at g
def d₀ : Input p := {d with seats := -1}
theorem R14separation : (model p).accepts d₀ ∧
    (∃ a, (submitted p).feasible d₀ a) ∧ ¬(∃ b, (model p).feasible d₀ b) := by
  have aa : (model p).accepts d₀ := by norm_num [model,p,d₀,d,Function.Injective,Depot,Fin.forall_fin_one]
  refine ⟨aa,⟨_,idleSubmitted d₀ aa (by norm_num [soc,d₀,d]) rfl rfl (fun _=>false)⟩,?_⟩
  rintro ⟨b,h⟩
  have c := (h.2.2.1 0 0).1.2.2.2.2.2.2.1
  norm_num [p,d₀,d,Rider] at c
namespace Concrete
abbrev p₁ : GParam := ⟨1,2,1,1⟩
def ix : Node p₁ → Nat
  | .inl _ => 0
  | .inr i => i.val+1
def tt (i j : Node p₁) : ℝ :=
  if ix i = ix j then 0 else if ix i = 1 ∧ ix j = 0 then 5 else 1
def ac (i j : Node p₁) : Bool := decide ((ix i+1)%3=ix j)
def d₁ : Input p₁ := ⟨fun _=>0,fun _=>0,fun _=>0,fun _=>1,fun _=>0,tt,fun _=>false,
  2,1,0,1,1,4,4,1,1,0,0,fun _=>0⟩
def v : Plan p₁ := ⟨fun _=>true,fun _ i=>decide (i.val=1),fun _ _ _=>true,fun _ i _=>decide (i.val=1),
  fun _ i a b => if i.val=1 then ac a b else false,
  fun _ i a=>if i.val=1 then if ix a=0 then 3 else (ix a:ℝ) else 0,fun _ _=>0,fun _ _=>0⟩
def out : C p₁ := (v,fun _ _=>1,fun _ _ i j=>if ac i j then (ix i:ℝ) else 0,fun q=>q.val)
end Concrete
open Concrete
theorem R14physical : (model p₁).accepts d₁ ∧
    (∃ z, (submitted p₁).feasible d₁ z) ∧ ¬(∃ y, (model p₁).feasible d₁ y) := by
  have ad : (model p₁).accepts d₁ := by
    norm_num [model,d₁,p₁,tt,ix,Node,Bus,Depot,Rider,Function.Injective,Fin.forall_fin_succ,
      Sum.forall,Fin.ext_iff]
  refine ⟨ad,⟨out,?_⟩,?_⟩
  · dsimp only [submitted]
    simp only [p₁, Fintype.sum_sum_type,Fin.sum_univ_succ]
    norm_num [p₁,d₁,v,out,ac,tt,ix,Node,Rider,Depot,Trip,Bus,Sum.forall,Fintype.sum_sum_type,
      Fin.sum_univ_succ,Fin.forall_fin_succ,Fin.ext_iff,Finset.filter_singleton]
  · rintro ⟨b,h⟩
    have t := (baseNeeded d₁ ad b h 0).2.2.2 0 (.inl 0)
    norm_num [d₁,tt,ix] at t
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical
