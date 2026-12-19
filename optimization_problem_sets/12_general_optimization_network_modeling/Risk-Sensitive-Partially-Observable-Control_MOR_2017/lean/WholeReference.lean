import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0541 · 按第 6.2 节核对同一可观测历史策略与平方效用。沿路径累加折扣成本，在终端平方，再按转移密度和先验积分。成本为正且有界，折扣因子小于一，故用各期截断期望的上确界表示无限期目标。共享 Borel 空间、有限观测与动作历史、先验、σ 有限乘积参考测度及正则性判据。策略看不到隐藏状态和累计成本。
structure Parameter where
  Visible : Type
  Hidden : Type
  Action : Type
  Hist : Type

structure Input (p : Parameter) where
  initial : p.Visible
  discount : ℝ
  lower : ℝ
  upper : ℝ
  densityCap : ℝ
  actionAllowed : (p.Visible → (p.Action → Prop))
  lastSeen : (p.Hist → p.Visible)
  startHistory : (p.Visible → p.Hist)
  appendHistory : (p.Hist → (p.Action → (p.Visible → p.Hist)))
  cost : (p.Visible → (p.Hidden → (p.Action → ℝ)))
  density : (p.Visible → (p.Hidden → (p.Action → (p.Visible → (p.Hidden → ℝ)))))
  integrateJoint : ((p.Visible → (p.Hidden → ℝ)) → ℝ)
  expectPrior : ((p.Hidden → ℝ) → ℝ)
  measurablePolicy : ((p.Hist → p.Action) → Prop)
  measurableSelector : ((p.Visible → p.Action) → Prop)
  compactUpper : ((p.Visible → (p.Action → Prop)) → Prop)
  borelGraph : ((p.Visible → (p.Action → Prop)) → Prop)
  boundedContinuousCost : ((p.Visible → (p.Action → Prop)) → ((p.Visible → (p.Hidden → (p.Action → ℝ))) → Prop))
  continuousDensity : ((p.Visible → (p.Action → Prop)) → ((p.Visible → (p.Hidden → (p.Action → (p.Visible → (p.Hidden → ℝ))))) → Prop))

structure Plan (p : Parameter) where
  policy : (p.Hist → p.Action)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (((0 < d.discount) ∧ (d.discount < 1)) ∧ ((0 < d.lower) ∧ (d.lower < d.upper)) ∧ (d.densityCap > 0)) ∧
    ((d.borelGraph d.actionAllowed) ∧ (d.compactUpper d.actionAllowed) ∧ (d.boundedContinuousCost d.actionAllowed d.cost) ∧ (d.continuousDensity d.actionAllowed d.density)) ∧
    (∃ v0 : (p.Visible → p.Action), ((d.measurableSelector v0) ∧ (∀ v1 : p.Visible, (d.actionAllowed v1 (v0 v1))))) ∧
    (∃ _v0 : p.Hidden, True) ∧
    (∀ v0 : p.Visible, ((d.lastSeen (d.startHistory v0)) = v0)) ∧
    (∀ v0 : p.Hist, (∀ v1 : p.Action, (∀ v2 : p.Visible, ((d.lastSeen (d.appendHistory v0 v1 v2)) = v2)))) ∧
    (∀ v0 : p.Visible, (∀ v1 : p.Hidden, (∀ v2 : p.Action, ((d.actionAllowed v0 v2) → (((d.lower ≤ (d.cost v0 v1 v2)) ∧ ((d.cost v0 v1 v2) ≤ d.upper)) ∧ ((d.integrateJoint (d.density v0 v1 v2)) = 1) ∧ (∀ v3 : p.Visible, (∀ v4 : p.Hidden, ((0 ≤ (d.density v0 v1 v2 v3 v4)) ∧ ((d.density v0 v1 v2 v3 v4) ≤ d.densityCap)))))))))
  feasible := fun d x =>
    (d.measurablePolicy x.policy) ∧
    (∀ v0 : p.Hist, (d.actionAllowed (d.lastSeen v0) (x.policy v0)))
  observe := fun _ x => x
  value := fun d x =>
    (sSup (Set.range (fun v0 : Nat => (d.expectPrior (fun v1 : p.Hidden => ((Nat.rec (motive := fun _ => (p.Hist → (p.Hidden → (ℝ → (ℝ → ℝ))))) (fun _v2 : p.Hist => (fun _v3 : p.Hidden => (fun v4 : ℝ => (fun _v5 : ℝ => (v4 ^ (2 : Nat)))))) (fun _v2 : Nat => (fun v3 : (p.Hist → (p.Hidden → (ℝ → (ℝ → ℝ)))) => (fun v4 : p.Hist => (fun v5 : p.Hidden => (fun v6 : ℝ => (fun v7 : ℝ => (d.integrateJoint (fun v8 : p.Visible => (fun v9 : p.Hidden => ((d.density (d.lastSeen v4) v5 (x.policy v4) v8 v9) * (v3 (d.appendHistory v4 (x.policy v4) v8) v9 (v6 + (v7 * (d.cost (d.lastSeen v4) v5 (x.policy v4)))) (v7 * d.discount)))))))))))) v0) (d.startHistory d.initial) v1 (0 : ℝ) (1 : ℝ)))))))
  sense := .min

end
end WholeReference
