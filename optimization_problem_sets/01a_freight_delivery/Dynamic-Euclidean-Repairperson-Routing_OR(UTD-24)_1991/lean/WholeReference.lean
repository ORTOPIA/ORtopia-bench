import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0527 · 以在线策略诱导的派单次序、开工时刻和车辆轨迹为公开行为。信息原语按当时可见历史检验，轨迹原语要求几乎处处速度为零或一，并核对位移上限，服务期间驻留且不可抢占。评测每项需求均获服务且平均系统时间有有限极限的策略，不假设服务时长二阶矩有限或额外的独立性。
structure Parameter where
  World : Type

structure Input (p : Parameter) where
  arrivalRate : ℝ
  meanService : ℝ
  area : ℝ
  arrival : (p.World → (Nat → ℝ))
  duration : (p.World → (Nat → ℝ))
  jobX : (p.World → (Nat → ℝ))
  jobY : (p.World → (Nat → ℝ))
  inside : (ℝ → (ℝ → Prop))
  expect : ((p.World → ℝ) → ℝ)
  almostSure : ((p.World → Prop) → Prop)
  unitSpeedOrWaiting : ((ℝ → ℝ) → ((ℝ → ℝ) → Prop))
  boundedConvexArea : ((ℝ → (ℝ → Prop)) → (ℝ → Prop))
  poissonArrivals : (ℝ → ((p.World → (Nat → ℝ)) → Prop))
  uniformIndependent : ((ℝ → (ℝ → Prop)) → ((p.World → (Nat → ℝ)) → ((p.World → (Nat → ℝ)) → Prop)))
  iidService : (ℝ → ((p.World → (Nat → ℝ)) → Prop))
  visibleReal : (ℝ → ((p.World → ℝ) → Prop))
  visibleEvent : (ℝ → ((p.World → Prop) → Prop))
  limitMean : ((Nat → ℝ) → ℝ)
  converges : ((Nat → ℝ) → Prop)

structure Plan (p : Parameter) where
  order : (p.World → (Nat → Nat))
  startService : (p.World → (Nat → ℝ))
  locX : (p.World → (ℝ → ℝ))
  locY : (p.World → (ℝ → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.arrivalRate > 0) ∧ (d.area > 0) ∧ (d.meanService > 0)) ∧
    ((d.boundedConvexArea d.inside d.area) ∧ (d.poissonArrivals d.arrivalRate d.arrival) ∧ (d.uniformIndependent d.inside d.jobX d.jobY) ∧ (d.iidService d.meanService d.duration)) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : Nat, (((d.arrival v0 v1) ≥ 0) ∧ ((d.duration v0 v1) ≥ 0) ∧ (d.inside (d.jobX v0 v1) (d.jobY v0 v1))))))
  feasible := fun d x =>
    (d.almostSure (fun v0 : p.World => (d.unitSpeedOrWaiting (x.locX v0) (x.locY v0)))) ∧
    (d.almostSure (fun v0 : p.World => ((∀ v1 : Nat, (∃ v2 : Nat, ((x.order v0 v2) = v1))) ∧ (∀ v1 : Nat, (∀ v2 : Nat, (((x.order v0 v1) = (x.order v0 v2)) → (v1 = v2))))))) ∧
    (∀ v0 : ℝ, ((0 ≤ v0) → ((d.visibleReal v0 (fun v1 : p.World => (x.locX v1 v0))) ∧ (d.visibleReal v0 (fun v1 : p.World => (x.locY v1 v0))) ∧ (∀ v1 : Nat, (d.visibleEvent v0 (fun v2 : p.World => ((x.startService v2 v1) ≤ v0)))) ∧ (∀ v1 : Nat, (∀ v2 : Nat, (d.visibleEvent v0 (fun v3 : p.World => (((x.startService v3 v2) ≤ v0) ∧ ((x.order v3 v1) = v2))))))))) ∧
    (d.almostSure (fun v0 : p.World => ((∀ v1 : Nat, (((x.startService v0 v1) ≥ (d.arrival v0 v1)) ∧ (∀ v2 : ℝ, ((((x.startService v0 v1) ≤ v2) ∧ (v2 ≤ ((x.startService v0 v1) + (d.duration v0 v1)))) → (((x.locX v0 v2) = (d.jobX v0 v1)) ∧ ((x.locY v0 v2) = (d.jobY v0 v1))))))) ∧ (∀ v1 : Nat, (((x.startService v0 (x.order v0 v1)) + (d.duration v0 (x.order v0 v1))) ≤ (x.startService v0 (x.order v0 (v1 + 1)))))))) ∧
    (d.almostSure (fun v0 : p.World => (∀ v1 : ℝ, ((v1 ≥ 0) → ((d.inside (x.locX v0 v1) (x.locY v0 v1)) ∧ (∀ v2 : ℝ, ((v1 ≤ v2) → (((((x.locX v0 v2) - (x.locX v0 v1)) ^ (2 : Nat)) + (((x.locY v0 v2) - (x.locY v0 v1)) ^ (2 : Nat))) ≤ ((v2 - v1) ^ (2 : Nat)))))))))) ∧
    (d.converges (fun v0 : Nat => (d.expect (fun v1 : p.World => (((x.startService v1 v0) + (d.duration v1 v0)) - (d.arrival v1 v0))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.limitMean (fun v0 : Nat => (d.expect (fun v1 : p.World => (((x.startService v1 v0) + (d.duration v1 v0)) - (d.arrival v1 v0))))))
  sense := .min

end
end WholeReference
