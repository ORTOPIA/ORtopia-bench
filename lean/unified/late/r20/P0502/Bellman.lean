import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Bellman
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0502 · 按原式 (30) 和已登记的重构证书，在任意给定观测状态及续值下比较单期调派、可用标志、转移和 Bellman 成本。式 (7)–(13) 的轨迹终点和载客量以及式 (17)–(19) 的乘客成本积分由双方共用，包含期内插值和退班计费时点约定。假设调度期覆盖所需提前期。式 (23) 未调派时位置记零。检查范围限于一步 Bellman 算子，不覆盖无限期未折现总和或四小时仿真。
structure Parameter where
  nTrip : Nat
  nSpare : Nat
  Shock : Type

structure Input (p : Parameter) where
  period : Nat
  routeLength : ℝ
  speed : ℝ
  alightTime : ℝ
  operationRate : ℝ
  timeLeft : ((Fin p.nSpare) → ℝ)
  sparePosition : ((Fin p.nSpare) → ℝ)
  scheduled : ((Fin p.nTrip) → ℝ)
  reached : (p.Shock → ((Fin p.nTrip) → ℝ))
  occupancy : (p.Shock → ((Fin p.nTrip) → ℝ))
  passengerIntegral : (p.Shock → ((Fin p.nTrip) → ℝ))
  retirementIntegral : (p.Shock → ((Fin p.nSpare) → ((Fin p.nTrip) → ℝ)))
  deadhead : (ℝ → (ℝ → ℝ))
  expectation : ((p.Shock → ℝ) → ℝ)
  continuation : (((Fin p.nTrip) → ℝ) → (((Fin p.nTrip) → ℝ) → (((Fin p.nSpare) → ℝ) → (((Fin p.nSpare) → ℝ) → ℝ))))

structure Plan (p : Parameter) where
  replacement : ((Fin p.nSpare) → ((Fin p.nTrip) → ℝ))
  available : ((Fin p.nSpare) → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.period > 0) ∧ (p.nTrip > 0) ∧ (d.routeLength > 0) ∧ (d.speed > 0)) ∧
    (∀ v0 : (Fin p.nSpare), ((d.timeLeft v0) ≥ 0))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nSpare), (((x.available v0) = 0) ∨ ((x.available v0) = 1))) ∧
    (∀ v0 : (Fin p.nSpare), (∀ v1 : (Fin p.nTrip), (((x.replacement v0 v1) = 0) ∨ ((x.replacement v0 v1) = 1)))) ∧
    (∀ v0 : (Fin p.nTrip), ((∑ v1 : (Fin p.nSpare), (x.replacement v1 v0)) ≤ 1)) ∧
    (∀ v0 : (Fin p.nSpare), (((∑ v1 : (Fin p.nTrip), (x.replacement v0 v1)) ≤ (x.available v0)) ∧ ((-(x.available v0)) < (d.timeLeft v0)) ∧ ((d.timeLeft v0) ≤ (((d.timeLeft v0) + (↑(d.period) : ℝ)) * (1 - (x.available v0))))))
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nTrip), ((d.expectation (fun v1 : p.Shock => (d.passengerIntegral v1 v0))) + (∑ v1 : (Fin p.nSpare), ((x.replacement v1 v0) * (((d.operationRate / d.speed) * (d.deadhead (d.sparePosition v1) (d.scheduled v0))) + (d.expectation (fun v2 : p.Shock => ((d.operationRate * ((d.routeLength / (2 * d.speed)) + (d.alightTime * (d.occupancy v2 v0)))) + (d.retirementIntegral v2 v1 v0))))))))) + (d.expectation (fun v0 : p.Shock => (d.continuation (fun v1 : (Fin p.nTrip) => ((1 - (∑ v2 : (Fin p.nSpare), (x.replacement v2 v1))) * ((d.scheduled v1) - (d.reached v0 v1)))) (d.occupancy v0) (fun v1 : (Fin p.nSpare) => (((1 - (∑ v2 : (Fin p.nTrip), (x.replacement v1 v2))) * (max ((d.timeLeft v1) - (↑(d.period) : ℝ)) 0)) + (∑ v2 : (Fin p.nTrip), ((x.replacement v1 v2) * ((d.routeLength / (2 * d.speed)) + (d.alightTime * (d.occupancy v0 v2))))))) (fun v1 : (Fin p.nSpare) => (∑ v2 : (Fin p.nTrip), ((x.replacement v1 v2) * (d.reached v0 v2))))))))
  sense := .min

end
end Bellman
