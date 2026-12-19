import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0511 · 比较同一份累计支付、公开历史停时与事件终止概率合同。两种初态均须满足全努力激励和参与约束，利润按指定初态计算。按原文第 8 页取左连续适应过程。共享停止律生成算子、折现时间积分与支付积分的期望、条件剩余支付、几乎必然性及按终止状态取值的折现期望。永不终止时末项取零。
structure Parameter where
  History : Type
  Stop : Type
  Law : Type

structure Input (p : Parameter) where
  initialUp : Prop
  up : (p.History → Prop)
  discount : ℝ
  revenue : ℝ
  costUp : ℝ
  costDown : ℝ
  breakSlow : ℝ
  breakFast : ℝ
  repairSlow : ℝ
  repairFast : ℝ
  precedes : (p.History → (p.History → Prop))
  predictable : ((p.History → Prop) → Prop)
  adapted : ((p.History → ℝ) → Prop)
  leftContinuous : ((p.History → ℝ) → Prop)
  jumpsAndDensity : ((p.History → ℝ) → Prop)
  stoppingTime : (p.Stop → Prop)
  stoppedLaw : (Prop → ((p.History → ℝ) → (p.Stop → ((p.History → ℝ) → p.Law))))
  flow : (p.Law → (ℝ → ((p.History → ℝ) → ℝ)))
  transfer : (p.Law → (ℝ → ((p.History → ℝ) → ℝ)))
  terminal : (p.Law → (ℝ → (ℝ → (ℝ → ℝ))))
  futureTransfer : (p.Law → (ℝ → ((p.History → ℝ) → (p.History → ℝ))))
  almostSureThroughStop : (p.Law → ((p.History → Prop) → Prop))

structure Plan (p : Parameter) where
  payment : (p.History → ℝ)
  termination : (p.History → ℝ)
  stop : p.Stop

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.discount > 0) ∧ (d.revenue > 0) ∧ (d.costUp ≥ 0) ∧ (d.costDown ≥ 0)) ∧
    ((0 < d.breakSlow) ∧ (d.breakSlow < d.breakFast) ∧ (0 < d.repairSlow) ∧ (d.repairSlow < d.repairFast))
  feasible := fun d x =>
    ((d.adapted x.payment) ∧ (d.leftContinuous x.payment) ∧ (d.jumpsAndDensity x.payment)) ∧
    ((d.stoppingTime x.stop) ∧ (d.adapted x.termination) ∧ (d.leftContinuous x.termination)) ∧
    (∀ v0 : p.History, (((x.payment v0) ≥ 0) ∧ ((x.termination v0) ≥ 0) ∧ ((x.termination v0) ≤ 1) ∧ (∀ v1 : p.History, ((d.precedes v1 v0) → ((x.payment v1) ≤ (x.payment v0)))))) ∧
    (∀ v0 : Prop, (∀ v1 : (p.History → Prop), ((d.predictable v1) → ((d.transfer (d.stoppedLaw v0 (fun v2 : p.History => (if (d.up v2) then d.breakSlow else d.repairFast)) x.stop x.termination) d.discount x.payment) ≥ ((d.transfer (d.stoppedLaw v0 (fun v2 : p.History => (if (d.up v2) then (if (v1 v2) then d.breakSlow else d.breakFast) else (if (v1 v2) then d.repairFast else d.repairSlow))) x.stop x.termination) d.discount x.payment) + (d.flow (d.stoppedLaw v0 (fun v2 : p.History => (if (d.up v2) then (if (v1 v2) then d.breakSlow else d.breakFast) else (if (v1 v2) then d.repairFast else d.repairSlow))) x.stop x.termination) d.discount (fun v2 : p.History => (if (v1 v2) then 0 else (if (d.up v2) then d.costUp else d.costDown))))))))) ∧
    (∀ v0 : Prop, (d.almostSureThroughStop (d.stoppedLaw v0 (fun v1 : p.History => (if (d.up v1) then d.breakSlow else d.repairFast)) x.stop x.termination) (fun v1 : p.History => ((d.futureTransfer (d.stoppedLaw v0 (fun v2 : p.History => (if (d.up v2) then d.breakSlow else d.repairFast)) x.stop x.termination) d.discount x.payment v1) ≥ 0))))
  observe := fun _ x => x
  value := fun d x =>
    (((d.flow (d.stoppedLaw d.initialUp (fun v0 : p.History => (if (d.up v0) then d.breakSlow else d.repairFast)) x.stop x.termination) d.discount (fun v0 : p.History => ((if (d.up v0) then d.revenue else 0) - (if (d.up v0) then d.costUp else d.costDown)))) - (d.transfer (d.stoppedLaw d.initialUp (fun v0 : p.History => (if (d.up v0) then d.breakSlow else d.repairFast)) x.stop x.termination) d.discount x.payment)) + (d.terminal (d.stoppedLaw d.initialUp (fun v0 : p.History => (if (d.up v0) then d.breakSlow else d.repairFast)) x.stop x.termination) d.discount (((d.revenue / d.discount) * (d.discount + d.repairSlow)) / ((d.discount + d.breakFast) + d.repairSlow)) (((d.revenue / d.discount) * d.repairSlow) / ((d.discount + d.breakFast) + d.repairSlow))))
  sense := .max

end
end WholeReference
