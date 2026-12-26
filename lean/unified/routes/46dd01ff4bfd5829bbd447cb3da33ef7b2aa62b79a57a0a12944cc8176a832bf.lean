-- counter
-- 双车库可复现。禁止出车的车库，能耗 3 高于电池 1 加 M=1，参考仍施加电量约束而不可行，提交可行。保留原始填充值与非车库反例。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1,1,1,1⟩
def d : Input p := ⟨fun _=>true,fun _ _=>true,fun _ _=>true,fun _ _=>true,fun _ _=>false,
  fun _=>0,fun _=>0,fun _ _=>0,fun _ _=>0,fun _ _=>0,fun _ _ _=>0,fun _ _ _=>0,
  fun _ _ _=>0,fun _ _=>0,1,0,fun _=>1,fun _=>1,1,0,1,fun _=>0,
  fun _=>0,0,fun _ _=>0,fun _ _=>0,fun _=>0,fun _=>0,fun _=>1⟩
def x : Plan p := ⟨fun _ _ _=>true,fun _ _ _=>true,fun _ _ _=>false,fun _ _=>true,
  fun _ _ _=>true,fun _ _ _=>true,fun _ _ _=>0,fun _ _ _=>1,
  fun _=>1,fun _ _=>0,fun _=>true,fun _=>1⟩
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d]
  · apply (same d (by simp [realSites,d]) (by simp [enough,d]) x).mpr
    dsimp only [gold,model]
    norm_num [network,connection,socOk,stationOk,d,x,mask,Trip,Bus,Site,Hour,p,bit,
      inbound,outbound,energy,chargingTime,ready,Fin.forall_fin_one,Fin.sum_univ_succ]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have hf := (h.2.1 0 0 0).2.1
    norm_num [x,d,bit] at hf
def d₀ : Input p := {d with depot := fun _=>false}
theorem R14separation : (model p).accepts d₀ ∧
    (∃ a, (submitted p).feasible d₀ a) ∧ ¬(∃ b, (model p).feasible d₀ b) := by
  have aa : (model p).accepts d₀ := by norm_num [model,p,d₀,d]
  refine ⟨aa,⟨x,?_⟩,?_⟩
  · change (submitted p).feasible d x
    apply (same d (by simp [realSites,d]) (by simp [enough,d]) x).mpr
    dsimp only [gold,model]
    norm_num [network,connection,socOk,stationOk,d,x,mask,Trip,Bus,Site,Hour,p,bit,
      inbound,outbound,energy,chargingTime,ready,Fin.forall_fin_one,Fin.sum_univ_succ]
  · rintro ⟨b,h⟩
    have f : b.first 0 0 0 = false := Bool.eq_false_iff.mpr (fun k=> Bool.false_ne_true
      (h.1.1 0 0 0 (.inl k)).1)
    have g : b.follow 0 0 0 = false := Bool.eq_false_iff.mpr (fun k=> Bool.false_ne_true
      (h.1.2.2.1 0 0 0 k).1)
    have a := (h.1.2.2.2.1 0).1
    norm_num [inbound,bit,p,Trip,Bus,Site,Fin.sum_univ_succ,f,g,Finset.filter_singleton] at a
namespace Concrete
abbrev p₁ : GParam := ⟨1,2,1,1⟩
def d₁ : Input p₁ := ⟨fun _=>true,fun _ _=>true,fun i _=>decide (i.val=0),fun _ i=>decide (i.val=0),fun _ _=>false,
  fun _=>0,fun _=>0,fun _ _=>0,fun _ _=>0,fun _ _=>0,fun _ i _=>if i.val=0 then 0 else 3,fun _ _ _=>0,
  fun _ _ _=>0,fun _ _=>0,1,0,fun _=>1,fun _=>1,1,0,1,fun _=>0,
  fun _=>0,0,fun _ _=>0,fun _ _=>0,fun _=>0,fun _=>0,fun _=>1⟩
def x₁ : Plan p₁ := ⟨fun i _ _=>decide (i.val=0),fun _ i _=>decide (i.val=0),fun _ _ _=>false,
  fun _ i=>decide (i.val=0),fun _ _ i=>decide (i.val=0),fun _ _ i=>decide (i.val=0),
  fun _ _ _=>0,fun _ _ _=>0,fun _=>1,fun _ _=>0,fun _=>true,fun _=>1⟩
end Concrete
open Concrete
theorem R14physical : (model p₁).accepts d₁ ∧
    (∃ z, (submitted p₁).feasible d₁ z) ∧ ¬(∃ y, (model p₁).feasible d₁ y) := by
  refine ⟨by norm_num [p₁,model,d₁],⟨x₁,?_⟩,?_⟩
  · apply (permittedSame d₁ (by simp [realSites,d₁]) x₁).mpr
    dsimp only [permitted]
    simp only [network,connection,permittedCharge,stationOk,inbound,outbound,energy,p₁,
      Trip,Site,Bus,Hour,Fin.sum_univ_succ]
    norm_num [d₁,x₁,mask,bit,ready,chargingTime,p₁,Fin.forall_fin_succ,Fin.sum_univ_succ]
  · rintro ⟨b,h⟩
    have s := h.2.2.1 0
    have a := s.1
    have t := (((s.2.2 0).2.2 1).1 rfl).1
    have z := ((h.1.2.1 1 0 0).1)
    have e : b.first 1 0 0 = false := Bool.eq_false_iff.mpr (fun k=> Bool.false_ne_true (z k))
    norm_num [d₁,p₁,e,bit] at t
    linarith
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical
