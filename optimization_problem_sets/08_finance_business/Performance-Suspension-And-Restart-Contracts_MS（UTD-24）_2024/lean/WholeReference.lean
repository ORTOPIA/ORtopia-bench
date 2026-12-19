import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0512 · 以累计支付、计划切换计数和随机切换强度为公开契约。历史携带时间及到达、切换记录。遵约下的概率核、适应性与可积性、支付分解、承诺路径及积分均按原题共享，切换积分仅计随机切换，折现切换费用计入零时刻。采用积分形式的承诺保持和工作时的局部激励条件。
structure Parameter where
  Hist : Type
  Omega : Type

structure Input (p : Parameter) where
  mu : ℝ
  baseRate : ℝ
  revenue : ℝ
  effort : ℝ
  operating : ℝ
  setup : ℝ
  rate : ℝ
  rho : ℝ
  cap : ℝ
  predictable : ((p.Hist → ℝ) → Prop)
  integrableRate : ((p.Hist → ℝ) → Prop)
  counting : ((p.Hist → Nat) → Prop)
  paymentProcess : ((p.Hist → ℝ) → Prop)
  flow : ((p.Hist → ℝ) → (p.Hist → ℝ))
  impulse : ((p.Hist → ℝ) → (p.Hist → ℝ))
  initial : (p.Omega → p.Hist)
  before : ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → Prop)))
  after : ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → Prop)))
  switches : ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → Nat)))
  priorPromise : ((p.Hist → ℝ) → ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → ℝ))))
  promise : ((p.Hist → ℝ) → ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → ℝ))))
  arrivalGain : ((p.Hist → ℝ) → ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → ℝ))))
  switchLoss : ((p.Hist → ℝ) → ((p.Hist → Nat) → ((p.Hist → ℝ) → (p.Hist → ℝ))))
  timeIntegral : ((p.Hist → ℝ) → (p.Hist → ℝ))
  arrivalIntegral : ((p.Hist → ℝ) → (p.Hist → ℝ))
  switchIntegral : ((p.Hist → ℝ) → (p.Hist → ℝ))
  discountedCount : (ℝ → (p.Omega → ℝ))
  discountedPayments : (ℝ → ((p.Hist → ℝ) → (p.Omega → ℝ)))
  discountedTime : (ℝ → ((p.Hist → ℝ) → (p.Omega → ℝ)))
  discountedChanges : (ℝ → ((p.Hist → ℝ) → (p.Omega → ℝ)))
  expect : ((p.Hist → Nat) → ((p.Hist → ℝ) → ((p.Omega → ℝ) → ℝ)))

structure Plan (p : Parameter) where
  paid : (p.Hist → ℝ)
  planned : (p.Hist → Nat)
  intensity : (p.Hist → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.baseRate ≥ 0) ∧
    (d.mu > d.baseRate) ∧
    (d.effort ≥ 0) ∧
    (d.operating ≥ d.effort) ∧
    (d.setup > 0) ∧
    ((d.revenue * (d.mu - d.baseRate)) > d.operating) ∧
    (d.rate > 0) ∧
    (d.rho ≥ d.rate) ∧
    (d.cap ≥ 0)
  feasible := fun d x =>
    (d.paymentProcess x.paid) ∧
    (d.counting x.planned) ∧
    (d.predictable x.intensity) ∧
    (d.integrableRate x.intensity) ∧
    (∀ v0 : p.Omega, (¬ (d.before x.planned x.intensity (d.initial v0)))) ∧
    (∀ v0 : p.Hist, (((x.intensity v0) ≥ 0) ∧ ((x.paid v0) ≥ 0) ∧ ((d.impulse x.paid v0) ≥ 0) ∧ ((d.flow x.paid v0) ≥ 0))) ∧
    (∀ v0 : p.Hist, (((d.switches x.planned x.intensity v0) ≤ 1) ∧ (((d.after x.planned x.intensity v0) ≠ (d.before x.planned x.intensity v0)) ↔ ((d.switches x.planned x.intensity v0) = 1)))) ∧
    (∀ v0 : p.Hist, ((d.flow x.paid v0) ≥ (if (d.after x.planned x.intensity v0) then d.effort else 0))) ∧
    (∀ v0 : p.Hist, ((d.after x.planned x.intensity v0) → ((d.arrivalGain x.paid x.planned x.intensity v0) ≥ (d.effort / (d.mu - d.baseRate))))) ∧
    (∀ v0 : p.Hist, ((0 ≤ (d.promise x.paid x.planned x.intensity v0)) ∧ ((d.promise x.paid x.planned x.intensity v0) ≤ d.cap))) ∧
    (∀ v0 : p.Hist, (((d.arrivalGain x.paid x.planned x.intensity v0) ≥ (-(d.priorPromise x.paid x.planned x.intensity v0))) ∧ ((d.switchLoss x.paid x.planned x.intensity v0) ≤ (d.priorPromise x.paid x.planned x.intensity v0)))) ∧
    (∀ v0 : p.Omega, ((d.priorPromise x.paid x.planned x.intensity (d.initial v0)) = (d.expect x.planned x.intensity (fun v1 : p.Omega => ((d.promise x.paid x.planned x.intensity (d.initial v1)) + (d.impulse x.paid (d.initial v1))))))) ∧
    (∀ v0 : p.Hist, ((d.promise x.paid x.planned x.intensity v0) = (((((d.expect x.planned x.intensity (fun v1 : p.Omega => ((d.promise x.paid x.planned x.intensity (d.initial v1)) + (d.impulse x.paid (d.initial v1))))) + (d.timeIntegral (fun v1 : p.Hist => ((((d.rho * (d.priorPromise x.paid x.planned x.intensity v1)) + (if (d.after x.planned x.intensity v1) then d.effort else 0)) - ((d.arrivalGain x.paid x.planned x.intensity v1) * (if (d.after x.planned x.intensity v1) then d.mu else d.baseRate))) + ((x.intensity v1) * (d.switchLoss x.paid x.planned x.intensity v1)))) v0)) - (x.paid v0)) + (d.arrivalIntegral (fun v1 : p.Hist => (d.arrivalGain x.paid x.planned x.intensity v1)) v0)) - (d.switchIntegral (fun v1 : p.Hist => (d.switchLoss x.paid x.planned x.intensity v1)) v0))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect x.planned x.intensity (fun v0 : p.Omega => ((((d.revenue * (d.discountedCount d.rate v0)) - (d.discountedPayments d.rate x.paid v0)) - ((d.operating - d.effort) * (d.discountedTime d.rate (fun v1 : p.Hist => (if (d.after x.planned x.intensity v1) then 1 else 0)) v0))) - (d.discountedChanges d.rate (fun v1 : p.Hist => (if ((¬ (d.before x.planned x.intensity v1)) ∧ (d.after x.planned x.intensity v1)) then d.setup else 0)) v0))))
  sense := .max

end
end WholeReference
