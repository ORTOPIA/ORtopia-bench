import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.ENNReal.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0540 · 按固定先验核对历史策略及无折扣总成本，允许正无穷。信念、动作分布及其积分由共享的 Borel 概率结构给定。历史空间是含先验、初始信号和有限动作与信号串的可观测历史按长度的不交并。逐个 Borel 动作事件检查策略核的可测性。以零期成本为零，按动作、后继状态、信号顺序递推，取截断值上确界。
structure Parameter where
  State : Type
  Signal : Type
  Action : Type
  Hist : Type
  Belief : Type
  Distribution : Type

structure Input (p : Parameter) where
  prior : p.Belief
  startHistory : (p.Belief → (p.Signal → p.Hist))
  extendHistory : (p.Hist → (p.Action → (p.Signal → p.Hist)))
  avgPrior : (p.Belief → ((p.State → ENNReal) → ENNReal))
  avgFirst : (p.State → ((p.Signal → ENNReal) → ENNReal))
  avgNext : (p.State → (p.Action → ((p.State → ENNReal) → ENNReal)))
  avgSignal : (p.Action → (p.State → ((p.Signal → ENNReal) → ENNReal)))
  avgAction : (p.Distribution → ((p.Action → ENNReal) → ENNReal))
  cost : (p.State → (p.Action → ENNReal))
  borelCost : ((p.State → (p.Action → ENNReal)) → Prop)
  isProbability : (p.Distribution → Prop)
  actionEvent : ((p.Action → Prop) → Prop)
  actionMass : (p.Distribution → ((p.Action → Prop) → ℝ))
  borelHistory : ((p.Hist → ℝ) → Prop)
  initialKernel : ((p.State → ((p.Signal → ENNReal) → ENNReal)) → Prop)
  transitionKernel : ((p.State → (p.Action → ((p.State → ENNReal) → ENNReal))) → Prop)
  signalKernel : ((p.Action → (p.State → ((p.Signal → ENNReal) → ENNReal))) → Prop)

structure Plan (p : Parameter) where
  policy : (p.Hist → p.Distribution)

abbrev Value (_ : Parameter) := ENNReal

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.borelCost d.cost) ∧
    ((d.initialKernel d.avgFirst) ∧ (d.transitionKernel d.avgNext) ∧ (d.signalKernel d.avgSignal))
  feasible := fun d x =>
    (∀ v0 : p.Hist, (d.isProbability (x.policy v0))) ∧
    (∀ v0 : (p.Action → Prop), ((d.actionEvent v0) → (d.borelHistory (fun v1 : p.Hist => (d.actionMass (x.policy v1) v0)))))
  observe := fun _ x => x
  value := fun d x =>
    (sSup (Set.range (fun v0 : Nat => (d.avgPrior d.prior (fun v1 : p.State => (d.avgFirst v1 (fun v2 : p.Signal => ((Nat.rec (motive := fun _ => (p.State → (p.Hist → ENNReal))) (fun _v3 : p.State => (fun _v4 : p.Hist => 0)) (fun _v3 : Nat => (fun v4 : (p.State → (p.Hist → ENNReal)) => (fun v5 : p.State => (fun v6 : p.Hist => (d.avgAction (x.policy v6) (fun v7 : p.Action => ((d.cost v5 v7) + (d.avgNext v5 v7 (fun v8 : p.State => (d.avgSignal v7 v8 (fun v9 : p.Signal => (v4 v8 (d.extendHistory v6 v7 v9))))))))))))) v0) v1 (d.startHistory d.prior v2)))))))))
  sense := .min

end
end WholeReference
