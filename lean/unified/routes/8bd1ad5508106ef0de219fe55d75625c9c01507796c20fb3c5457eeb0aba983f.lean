-- counter
-- 原图允许逆向直达。另证非负的运行时间和减速时间也可因数据不一致产生负净行程，参考可行而提交不可行。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨0,0,1,1,fun _=>0,0⟩
def d : Input p := ⟨fun _=>1,fun _ _=>0,fun _ _=>1,fun _ _=>1,fun _ _=>1,fun _=>0,
  fun _=>0,fun _=>0,fun _ _=>0,fun _ _=>0,fun _ _=>1,fun _ _=>0,fun _ _=>0,
  1,fun a b _=>decide (b<a),fun _ _ _=>1,1,fun _=>1,fun _=>1,fun _ _=>0,fun _ _ _=>0,1,1,1,1,1⟩
def u : Plan p := ⟨⟨fun _ _=>false,fun _ _=>0,fun _ _=>0⟩,fun _=>
  ⟨fun _ _=>0,fun a b _=>if b<a then some 0 else none,Fin.elim0⟩⟩
def x : Plan p × Levels p := (u,fun _ _ _=>0)
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,p,d,WholeReference.Group,Scenario,IsEmpty.forall_iff,Fin.sum_univ_succ]
  · dsimp only [submitted]
    norm_num [x,u,d,p,Fin.forall_fin_succ,IsEmpty.forall_iff]
  · rintro ⟨y,h,e,v⟩
    change y = u at e
    subst y
    have a := ((h.2 0).1 1 0 0 (by decide)).2
    exact (by decide : ¬((1:Station p)<0)) a
namespace TCase
abbrev p₁ : GParam := ⟨1,1,2,1,fun _=>0,0⟩
def dwell : Train p₁ → Station p₁ → ℝ := fun _ t => if t.val=1 then 2 else 0
def d₁ : Input p₁ := ⟨fun _=>1,fun _ _=>0,fun _ _=>1,fun _ _=>1,fun _ _=>1,fun _=>2,
  fun _=>0,fun _=>0,dwell,dwell,fun _ _=>0,fun _ _=>0,fun _ _=>1,
  1,fun _ _ _=>false,fun _ _ _=>1,1,fun _=>1,fun _=>1,fun _ _=>0,fun _ _ _=>0,1,1,1,1,1⟩
def tr : Train p₁ → Station p₁ → Minute p₁ := fun _ s=>if s.val = 0 then 1 else 0
def v₁ : Plan p₁ := ⟨⟨fun _ s=>decide (s.val ≠ 1),tr,tr⟩,fun _=>
  ⟨fun _ _=>0,fun _ _ _=>none,Fin.elim0⟩⟩
end TCase
open TCase
theorem R14separation : (model p₁).accepts d₁ ∧
    (∃ a, (model p₁).feasible d₁ a) ∧ ¬(∃ b, (submitted p₁).feasible d₁ b) := by
  refine ⟨?_,⟨v₁,?_⟩,?_⟩
  · norm_num [model,p₁,d₁,WholeReference.Group,Scenario,IsEmpty.forall_iff,Fin.sum_univ_succ]
  · dsimp only [model]
    norm_num [p₁,d₁,v₁,timetableOk,responseOk,tr,dwell,stock,modules,directModules,clock,bit,
      Minute,Train,Station,Scenario,WholeReference.Group,IsEmpty.forall_iff,Fin.forall_fin_succ,Fin.sum_univ_succ]
  · rintro ⟨b,h⟩
    have a := h.2.2.2.1 0 0 1 (by decide)
    have m := (h.2.1 0 1).1.1
    have t := (b.1.shared.departure 0 1).isLt
    have l := Nat.cast_nonneg (α:=ℝ) (b.1.shared.arrival 0 1).val
    have tt : ((b.1.shared.departure 0 1).val:ℝ) < 2 := by exact_mod_cast (show (b.1.shared.departure 0 1).val<2 from t)
    by_cases k:b.1.shared.stops 0 1=true
    · norm_num [d₁,dwell,k] at m
      linarith
    · norm_num [d₁,k] at a
      have e : ((b.1.shared.departure 0 0).val:ℝ) ≤ (b.1.shared.arrival 0 1).val :=
        Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp a.1)
      linarith [a.2]
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation
