import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0500 · 按式 (33)–(37) 比较共用汇集间隔、各区半径和供需密度轨迹。时间域是整个闭规划期。取正需求到达率，微分、积分与式 (30) 的局部概率和距离核共用，包括非整数人数及零半径、零密度时的端点约定。
structure Parameter where
  Time : Type
  nZone : Nat

structure Input (p : Parameter) where
  start : p.Time
  finish : p.Time
  horizon : ℝ
  volume : ((Fin p.nZone) → ℝ)
  demand0 : ((Fin p.nZone) → ℝ)
  supply0 : ((Fin p.nZone) → ℝ)
  arrivals : (p.Time → ((Fin p.nZone) → ℝ))
  vehicles : (p.Time → ((Fin p.nZone) → ℝ))
  derivative : ((p.Time → ℝ) → (p.Time → ℝ))
  differentiable : ((p.Time → ℝ) → Prop)
  integrate : ((p.Time → ℝ) → ℝ)
  probability : (ℝ → (ℝ → (ℝ → (ℝ → ℝ))))
  distance : (ℝ → (ℝ → (ℝ → (ℝ → ℝ))))

structure Plan (p : Parameter) where
  interval : (p.Time → ℝ)
  radius : (p.Time → ((Fin p.nZone) → ℝ))
  demand : (p.Time → ((Fin p.nZone) → ℝ))
  supply : (p.Time → ((Fin p.nZone) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nZone > 0) ∧
    (d.horizon > 0) ∧
    (∀ v0 : (Fin p.nZone), (((d.volume v0) > 0) ∧ ((d.demand0 v0) ≥ 0) ∧ ((d.supply0 v0) ≥ (d.demand0 v0)))) ∧
    (∀ v0 : p.Time, (∀ v1 : (Fin p.nZone), (((d.arrivals v0 v1) > 0) ∧ ((d.vehicles v0 v1) ≥ 0))))
  feasible := fun d x =>
    (∀ v0 : (Fin p.nZone), (((x.demand d.start v0) = (d.demand0 v0)) ∧ ((x.supply d.start v0) = (d.supply0 v0)))) ∧
    (∀ v0 : (Fin p.nZone), ((d.differentiable (fun v1 : p.Time => (x.demand v1 v0))) ∧ (d.differentiable (fun v1 : p.Time => (x.supply v1 v0))))) ∧
    (∀ v0 : p.Time, (∀ v1 : (Fin p.nZone), ((0 ≤ (x.demand v0 v1)) ∧ ((x.demand v0 v1) ≤ (x.supply v0 v1)) ∧ (((1 : ℝ) / ((d.arrivals v0 v1) * (d.volume v1))) ≤ (x.interval v0)) ∧ ((x.interval v0) ≤ d.horizon) ∧ (0 ≤ (x.radius v0 v1)) ∧ ((x.radius v0 v1) ≤ 1)))) ∧
    (∀ v0 : p.Time, (∀ v1 : (Fin p.nZone), (((d.derivative (fun v2 : p.Time => (x.demand v2 v1)) v0) = ((d.arrivals v0 v1) - (((d.probability (x.demand v0 v1) (x.supply v0 v1) (x.radius v0 v1) (d.volume v1)) * (x.demand v0 v1)) / (x.interval v0)))) ∧ ((d.derivative (fun v2 : p.Time => (x.supply v2 v1)) v0) = ((d.vehicles v0 v1) - (((d.probability (x.demand v0 v1) (x.supply v0 v1) (x.radius v0 v1) (d.volume v1)) * (x.demand v0 v1)) / (x.interval v0)))))))
  observe := fun _ x => x
  value := fun d x =>
    ((∑ v0 : (Fin p.nZone), (((x.demand d.finish v0) + (x.supply d.finish v0)) * (d.volume v0))) + (d.integrate (fun v0 : p.Time => (∑ v1 : (Fin p.nZone), ((((((x.demand v0 v1) * (d.probability (x.demand v0 v1) (x.supply v0 v1) (x.radius v0 v1) (d.volume v1))) * (d.distance (x.demand v0 v1) (x.supply v0 v1) (x.radius v0 v1) (d.volume v1))) / (x.interval v0)) + (((d.arrivals v0 v1) * (x.interval v0)) / 2)) + ((x.demand v0 v1) * (1 - (d.probability (x.demand v0 v1) (x.supply v0 v1) (x.radius v0 v1) (d.volume v1)))))))))
  sense := .min

end
end WholeReference
