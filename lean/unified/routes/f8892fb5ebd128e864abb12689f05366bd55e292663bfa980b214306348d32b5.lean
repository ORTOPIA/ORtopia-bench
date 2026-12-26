-- counter
-- 两天一组正配额。首日不设额度、次日限 1，风险水平 1/2。参考首日免费满足，提交仍要求首日零配额，代价至少 1。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open private WholeReference.validCost WholeReference.groupUse WholeReference.allowed WholeReference.cost from WholeReference
namespace Small
abbrev p : GParam := ⟨0,0,1,1,0,0,1,fun _ => 0⟩
def z : Demand p 0 := ⟨fun _ _ => false,fun _ _ => false,fun _ _ => 0,fun _ => 0,fun _ _ => 0⟩
def a : Allocation p 0 := ⟨fun _ _ _ => false,fun _ _ => false⟩
def d : Input p := ⟨z,fun _ => z,fun _ _ => false,fun _ _ => false,fun _ _ => 1,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0⟩
def x : Plan p := ⟨fun _ => 0,a,fun _ => a,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,0,0⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d,WholeReference.validCost,IsEmpty.forall_iff]
  · dsimp only [model]
    norm_num [p,d,x,WholeReference.allowed,WholeReference.groupUse,WholeReference.cost,IsEmpty.forall_iff,G,L,S,T,O]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have g := h.2.2.2.2.2.2.1 0 1
    norm_num [p,d,x] at g
open private WholeReference.summed WholeReference.bit from WholeReference
namespace TCase
abbrev p₁ : GParam := ⟨1,1,1,0,0,1,1,fun _=>0⟩
def k₁ : Demand p₁ 1 := ⟨fun _ _=>true,fun _ _=>true,fun _ _=>0,fun _=>1,fun _ _=>0⟩
def z₁ : Demand p₁ 0 := ⟨fun _ _=>false,fun _ _=>false,fun _ _=>0,fun _=>0,fun _ _=>0⟩
def a₁ : Allocation p₁ 1 := ⟨fun _ _ _=>true,fun _ _=>true⟩
def z₂ : Allocation p₁ 0 := ⟨fun _ _ _=>false,fun _ _=>false⟩
def d₁ : Input p₁ := ⟨k₁,fun _=>z₁,fun _ _=>true,fun _ _=>false,fun _ _=>0,
  fun _=>1,fun _=>1,fun _=>1,fun _=>0,0⟩
def x₁ : Plan p₁ := ⟨fun _=>0,a₁,fun _=>z₂,fun _=>0,fun _=>0,fun _ _=>0,fun _=>0,fun _=>0,0,0⟩
end TCase
open TCase
theorem R14separation : (model p₁).accepts d₁ ∧
    (∃ a, (model p₁).feasible d₁ a ∧ (model p₁).value d₁ a = 0) ∧
    (∀ b, (submitted p₁).feasible d₁ b → 1 ≤ (submitted p₁).value d₁ b) := by
  refine ⟨?_,⟨x₁,?_,?_⟩,?_⟩
  · norm_num [model,p₁,d₁,k₁,z₁,WholeReference.validCost,IsEmpty.forall_iff]
  · dsimp only [model]
    norm_num [p₁,d₁,x₁,a₁,k₁,WholeReference.allowed,WholeReference.groupUse,WholeReference.cost,
      WholeReference.bit,WholeReference.summed,IsEmpty.forall_iff,G,L,S,T,O,Fin.sum_univ_succ]
  · dsimp only [model]
    norm_num [p₁,d₁,x₁,a₁,k₁,WholeReference.cost,WholeReference.summed,WholeReference.bit,
      G,L,S,T,O,Fin.sum_univ_succ]
  · intro b h
    have g := h.2.2.2.2.2.2.1 0 0
    have a := (h.2.2.2.2.2.2.2.2.2.2.1 0).1
    have c := (h.2.2.2.2.2.2.2.2.2.2.2.1 0).2
    have tail := h.2.2.2.2.2.2.2.2.2.2.2.2
    change Plan p₁ at b
    change (model p₁).value d₁ b ≥ 1
    dsimp only [model]
    norm_num [p₁,d₁,a₁,k₁,WholeReference.cost,WholeReference.summed,WholeReference.bit,
      G,L,S,T,O,Fin.sum_univ_succ] at g a c tail ⊢
    have z : (Finset.univ : Finset (T p₁)) = {0} := by decide
    by_cases k : b.known.dock 0 0 0 = true
    · norm_num [Finset.filter_singleton,k] at g
    · simp [z,Finset.filter_singleton,k]
      linarith
namespace Days
abbrev p₂ : GParam := ⟨1,1,1,1,0,1,1,fun _=>0⟩
def k : Demand p₂ 1 := ⟨fun _ _=>true,fun _ _=>true,fun _ t=>t.val,fun _=>1,fun _ _=>0⟩
def z : Demand p₂ 0 := ⟨fun _ _=>false,fun _ _=>false,fun _ _=>0,fun _=>0,fun _ _=>0⟩
def a : Allocation p₂ 1 := ⟨fun _ _ t=>decide (t.val=0),fun _ _=>true⟩
def z₀ : Allocation p₂ 0 := ⟨fun _ _ _=>false,fun _ _=>false⟩
def d₂ : Input p₂ := ⟨k,fun _=>z,fun _ _=>true,fun _ t=>decide (t.val=1),fun _ t=>t.val,
  fun _=>1,fun _=>1,fun _=>1,fun _=>0,1/2⟩
def x₂ : Plan p₂ := ⟨fun _=>0,a,fun _=>z₀,fun _=>0,fun _=>0,fun _ t=>t.val,fun _=>0,fun _=>0,0,0⟩
end Days
open Days
theorem R14physical : (model p₂).accepts d₂ ∧ (∀ g,∃ t,d₂.limited g t=true ∧ d₂.throughput g t>0) ∧
    (∃ a, (model p₂).feasible d₂ a ∧ (model p₂).value d₂ a = 0) ∧
    (∀ b, (submitted p₂).feasible d₂ b → 1 ≤ (submitted p₂).value d₂ b) := by
  refine ⟨?_,fun g=>⟨1,rfl,Nat.zero_lt_succ 0⟩,⟨x₂,?_,?_⟩,?_⟩
  · norm_num [model,p₂,d₂,Days.k,Days.z,WholeReference.validCost,IsEmpty.forall_iff]
  · dsimp only [model]
    simp only [p₂,WholeReference.allowed,WholeReference.groupUse,WholeReference.cost,
      WholeReference.summed,G,L,S,T,O,Fin.sum_univ_succ]
    norm_num [p₂,d₂,x₂,Days.a,Days.k,WholeReference.bit,IsEmpty.forall_iff,
      Fin.sum_univ_succ,Fin.forall_fin_succ]
  · dsimp only [model]
    simp only [p₂,WholeReference.cost,WholeReference.summed,G,L,S,T,O,Fin.sum_univ_succ]
    norm_num [p₂,d₂,x₂,Days.a,Days.k,WholeReference.bit]
  · intro b h
    have g := h.2.2.2.2.2.2.1 0 0
    have a := (h.2.2.2.2.2.2.2.2.2.2.1 0).1
    have c := (h.2.2.2.2.2.2.2.2.2.2.2.1 0)
    have tail := h.2.2.2.2.2.2.2.2.2.2.2.2
    change Plan p₂ at b
    change (model p₂).value d₂ b ≥ 1
    dsimp only [model]
    simp only [p₂,WholeReference.cost,WholeReference.summed,G,L,S,T,O,Fin.sum_univ_succ] at g a c tail ⊢
    norm_num [p₂,d₂,Days.k,WholeReference.bit,Finset.filter_singleton] at g a c tail ⊢
    by_cases q : b.known.dock 0 0 0 = true
    · norm_num [Finset.filter_singleton,q] at g
    · simp [q]
      linarith
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical
