import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0508 · 按式 (2.6) 和定义 2.1 比较资源份额及累计支付。History 编码时间与观测到的事件史。可预测性、适应性、路径前缀、左极限、跳跃与流量分解、按时间或计数过程的积分及全努力下的折现期望共用。承诺效用与跳幅为存在量，非对角跳幅允许负值。承诺等式从初始值起按 (0,t] 积分。
structure Parameter where
  nAgent : Nat
  History : Type

structure Input (p : Parameter) where
  discount : ℝ
  platformRevenue : ℝ
  agentRevenue : ℝ
  lowRate : ℝ
  highRate : ℝ
  loss : ℝ
  benefit : ℝ
  upper : ℝ
  start : p.History
  precedes : (p.History → (p.History → Prop))
  predictable : ((p.History → ℝ) → Prop)
  adapted : ((p.History → ℝ) → Prop)
  rightContinuous : ((p.History → ℝ) → Prop)
  jumpsAndDensity : ((p.History → ℝ) → Prop)
  pre : ((p.History → ℝ) → (p.History → ℝ))
  integrateTo : (p.History → ((p.History → ℝ) → ℝ))
  countIntegralTo : ((Fin p.nAgent) → (p.History → ((p.History → ℝ) → ℝ)))
  discountedPayment : (ℝ → (ℝ → ((p.History → ℝ) → ℝ)))
  discountedFlow : (ℝ → (ℝ → ((p.History → ℝ) → ℝ)))

structure Plan (p : Parameter) where
  share : ((Fin p.nAgent) → (p.History → ℝ))
  pay : ((Fin p.nAgent) → (p.History → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nAgent > 0) ∧ (d.discount > 0) ∧ (d.lowRate ≥ 0) ∧ (d.highRate > d.lowRate)) ∧
    ((d.platformRevenue ≥ 0) ∧ (d.agentRevenue ≥ 0) ∧ (d.loss ≥ 0) ∧ (d.benefit ≥ 0) ∧ (d.upper ≥ 0))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nAgent), ((d.predictable (x.share v0)) ∧ (d.predictable (x.pay v0)) ∧ (d.jumpsAndDensity (x.pay v0)))) ∧
    (∀ v0 : p.History, (((∑ v1 : (Fin p.nAgent), (x.share v1 v0)) = 1) ∧ (∀ v1 : (Fin p.nAgent), (((x.share v1 v0) ≥ 0) ∧ ((x.pay v1 v0) ≥ 0) ∧ (∀ v2 : p.History, ((d.precedes v2 v0) → ((x.pay v1 v2) ≤ (x.pay v1 v0)))))))) ∧
    (∃ v0 : ((Fin p.nAgent) → (p.History → ℝ)), (∃ v1 : ((Fin p.nAgent) → ((Fin p.nAgent) → (p.History → ℝ))), (∀ v2 : (Fin p.nAgent), ((d.adapted (v0 v2)) ∧ (d.rightContinuous (v0 v2)) ∧ ((v0 v2 d.start) = (d.pre (v0 v2) d.start)) ∧ ((v0 v2 d.start) = ((d.discountedPayment d.lowRate d.discount (x.pay v2)) + (d.agentRevenue * (d.discountedFlow d.lowRate d.discount (x.share v2))))) ∧ (∀ v3 : (Fin p.nAgent), (d.predictable (v1 v2 v3))) ∧ (∀ v3 : p.History, (((v0 v2 v3) ≥ 0) ∧ ((v0 v2 v3) ≤ d.upper) ∧ ((v1 v2 v2 v3) ≥ ((d.benefit / (d.highRate - d.lowRate)) * (x.share v2 v3))) ∧ (∀ v4 : (Fin p.nAgent), ((v1 v2 v4 v3) ≤ (d.pre (v0 v2) v3))) ∧ ((v0 v2 v3) = ((((v0 v2 d.start) + (d.integrateTo v3 (fun v4 : p.History => (((d.discount * (d.pre (v0 v2) v4)) - (d.agentRevenue * (x.share v2 v4))) + (∑ v5 : (Fin p.nAgent), (d.lowRate * (v1 v2 v5 v4))))))) - (∑ v4 : (Fin p.nAgent), (d.countIntegralTo v4 v3 (v1 v2 v4)))) - ((x.pay v2 v3) - (x.pay v2 d.start))))))))))
  observe := fun _ x => x
  value := fun d x =>
    (((d.platformRevenue - (d.lowRate * d.loss)) / d.discount) - (∑ v0 : (Fin p.nAgent), (d.discountedPayment d.lowRate d.discount (x.pay v0))))
  sense := .max

end
end WholeReference
