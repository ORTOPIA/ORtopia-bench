-- counter
-- 一整年、多岗位服务约束启用、概率 1/2。统一输入的对数损失取正，提交要求负，纯符号差异；符号适配另有正证。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨0,0⟩
def S (k : ℕ) := ∑ n ∈ Finset.range k, (1/2:ℝ)^(n+1)/(n+1:ℝ)
lemma bnd (k : ℕ) : S k ≤ 1 - (1/2:ℝ)^k := by
  induction k with
  | zero => norm_num [S]
  | succ k ih =>
    have h : (1/2:ℝ)^(k+1)/(k+1:ℝ) ≤ (1/2:ℝ)^(k+1) := div_le_self (by positivity) (by simp)
    unfold S at *
    rw [Finset.sum_range_succ]
    rw [pow_succ] at h ⊢
    linarith
lemma logL : logCoefficient (1/2:ℝ) (sSup (Set.range S)) := by
  refine isLUB_csSup (Set.range_nonempty S) ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (bnd k).trans (sub_le_self _ (by positivity))
def m : Risk → Health → Health → ℝ := fun _ _ j => if j = 13 then 1 else 0
def d : Input p := ⟨fun _=>0,fun _ _ _=>0,fun _ _ _=>0,m,m,1,1,fun _=>0,
  fun _=>0,fun _ _=>0,fun _=>0,fun _=>0,fun _ _=>false,fun _ _=>0,fun _ _=>0,
  fun _=>1/2,fun _=>1,fun _=>sSup (Set.range S),fun _=>0,fun _=>0,1⟩
def x : Decision p := ⟨⟨fun _ _ _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _ _=>0,fun _ _=>1⟩, fun _ _ _=>0⟩
lemma hd : (model p).accepts d := by
  have sm : stochastic m := by simp [stochastic,m,apply_ite]
  norm_num [model,legal,d,p,popBound,Month,sm,logL]
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · exact hd
  · dsimp only [model]
    norm_num [feasible,x,d,p,Month,IsEmpty.forall_iff,popBound]
    exact fun _ t => Fin.elim0 t
  · rintro ⟨y,h,e,v⟩
    exact rawConflict d hd y h
theorem R14separation : (model p).accepts d ∧
    (∃ z, (model p).feasible d z) ∧ ¬(∃ y, (submitted p).feasible d y) := by
  refine ⟨?_,⟨x,?_⟩,?_⟩
  · exact hd
  · dsimp only [model]
    norm_num [feasible,x,d,p,Month,IsEmpty.forall_iff,popBound]
    exact fun _ t => Fin.elim0 t
  · rintro ⟨y,h⟩
    exact rawConflict d hd y h

namespace Concrete
abbrev p₁ : GParam := ⟨1,0⟩
def d₁ : Input p₁ := ⟨fun _=>0,fun _ _ _=>0,fun _ _ _=>0,m,m,1,1,fun _=>0,
  fun _=>0,fun _ _=>0,fun _=>0,fun _=>1,fun _ _=>true,fun _ _=>1,fun _ _=>1,
  fun _=>1/2,fun _=>1,fun _=>sSup (Set.range S),fun _=>0,fun _=>0,1⟩
def x₁ : Decision p₁ := ⟨⟨fun _ _ _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _ _ _=>0,fun _ _=>0,fun _ _=>1⟩,fun _ _ _=>0⟩
end Concrete
open Concrete
theorem R14physical : (model p₁).accepts d₁ ∧
    (∃ z, (model p₁).feasible d₁ z) ∧ ¬(∃ y, (submitted p₁).feasible d₁ y) := by
  have sm : stochastic m := by simp [stochastic,m,apply_ite]
  have ad : (model p₁).accepts d₁ := by norm_num [model,legal,d₁,p₁,popBound,sm,logL]
  refine ⟨ad,⟨x₁,?_⟩,?_⟩
  · have L : sSup (Set.range S) ≤ 1 :=
      csSup_le (Set.range_nonempty S) (by rintro _ ⟨k,rfl⟩; exact (bnd k).trans (sub_le_self _ (by positivity)))
    dsimp only [model]
    norm_num [feasible,transitions,envelope,popBound,careCost,work,d₁,p₁,x₁]
    exact ⟨fun b => by split <;> norm_num,L⟩
  · rintro ⟨y,h⟩
    exact rawConflict d₁ ad y h
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical
