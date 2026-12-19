import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0526 · 优化按当前事件状态选站的策略，未完成医院服务的车以全零行表示无动作。事件转移包含给定的优先级派车、队列及随机历时规则。iterateEvent 为自然数递推，按转移起点的绝对时刻折现至全事件序列，超时严格大于阈值，采用期望有限的成本口径。六基函数近似不作为最优性条件。
structure Parameter where
  World : Type
  EventState : Type
  nAmbulance : Nat
  nBase : Nat

structure Input (p : Parameter) where
  initial : p.EventState
  horizon : ℝ
  threshold : ℝ
  discount : ℝ
  finishHospital : (p.EventState → ((Fin p.nAmbulance) → Prop))
  eventTime : (p.EventState → ℝ)
  atScene : (p.EventState → (p.EventState → Prop))
  urgent : (p.EventState → (p.EventState → Prop))
  callTime : (p.EventState → (p.EventState → ℝ))
  step : (Nat → (p.World → (p.EventState → (((Fin p.nAmbulance) → ((Fin p.nBase) → Nat)) → p.EventState))))
  iterateEvent : (p.EventState → ((Nat → (p.EventState → p.EventState)) → (Nat → p.EventState)))
  powReal : (ℝ → (ℝ → ℝ))
  countSeries : ((Nat → ℝ) → ℝ)
  expectation : ((p.World → ℝ) → ℝ)

structure Plan (p : Parameter) where
  route : (p.EventState → ((Fin p.nAmbulance) → ((Fin p.nBase) → Nat)))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nBase > 0) ∧ (p.nAmbulance > 0) ∧ (d.horizon ≥ 0) ∧ (d.threshold ≥ 0) ∧ (0 ≤ d.discount) ∧ (d.discount < 1)) ∧
    (∀ v0 : (Nat → (p.EventState → p.EventState)), (((d.iterateEvent d.initial v0 0) = d.initial) ∧ (∀ v1 : Nat, ((d.iterateEvent d.initial v0 (v1 + 1)) = (v0 v1 (d.iterateEvent d.initial v0 v1)))))) ∧
    (∀ v0 : p.EventState, (∀ v1 : (Fin p.nAmbulance), (∀ v2 : (Fin p.nAmbulance), (((d.finishHospital v0 v1) ∧ (d.finishHospital v0 v2)) → (v1 = v2)))))
  feasible := fun d x =>
    (∀ v0 : p.EventState, (∀ v1 : (Fin p.nAmbulance), ((∀ v2 : (Fin p.nBase), (((x.route v0 v1 v2) = 0) ∨ ((x.route v0 v1 v2) = 1))) ∧ ((∑ v2 : (Fin p.nBase), (x.route v0 v1 v2)) = (if (d.finishHospital v0 v1) then 1 else 0)))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expectation (fun v0 : p.World => (d.countSeries (fun v1 : Nat => ((d.powReal d.discount (d.eventTime (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) v1))) * (if (((d.eventTime (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) v1)) ≤ d.horizon) ∧ (d.atScene (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) v1) (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) (v1 + 1))) ∧ (d.urgent (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) v1) (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) (v1 + 1))) ∧ (((d.eventTime (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) (v1 + 1))) - (d.callTime (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) v1) (d.iterateEvent d.initial (fun v2 : Nat => (fun v3 : p.EventState => (d.step v2 v0 v3 (x.route v3)))) (v1 + 1)))) > d.threshold)) then 1 else 0))))))
  sense := .min

end
end WholeReference
