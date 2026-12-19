import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0509 · 比较可预测定价与适应的等待时间。共享满足假设 1 的效用、边际效用及其逆、等待成本，以及泊松过程上的历史、左极限、到达求和、积分与期望。按式 (45) 处理低价，按式 (6) 令净效用为零者加入。目标取正时间趋于无穷的下极限。
structure Parameter where
  History : Type
  Omega : Type

structure Input (p : Parameter) where
  cap : ℝ
  rate : ℝ
  usage : (ℝ → ℝ)
  marginal : (ℝ → ℝ)
  inverse : (ℝ → ℝ)
  waitCost : (ℝ → ℝ)
  start : p.History
  point : (p.Omega → (ℝ → p.History))
  pre : ((p.History → ℝ) → (p.History → ℝ))
  predictable : ((p.History → ℝ) → Prop)
  adapted : ((p.History → ℝ) → Prop)
  arrivalSumTo : (p.History → ((p.History → ℝ) → ℝ))
  timeIntegralTo : (p.History → ((p.History → ℝ) → ℝ))
  expect : (ℝ → ((p.Omega → ℝ) → ℝ))
  limitInferior : ((ℝ → ℝ) → ℝ)

structure Plan (p : Parameter) where
  price : (p.History → ℝ)
  work : (p.History → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((d.rate > 0) ∧ (d.cap > 0) ∧ ((d.usage 0) = 0) ∧ ((d.waitCost 0) = 0) ∧ ((d.marginal d.cap) ≥ 0)) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.cap)) → (((d.usage v0) ≥ 0) ∧ ((d.marginal v0) ≥ 0) ∧ ((d.marginal v0) ≤ (d.marginal 0)) ∧ ((d.inverse (d.marginal v0)) = v0)))) ∧
    (∀ v0 : ℝ, ((((d.marginal d.cap) ≤ v0) ∧ (v0 ≤ (d.marginal 0))) → ((0 ≤ (d.inverse v0)) ∧ ((d.inverse v0) ≤ d.cap) ∧ ((d.marginal (d.inverse v0)) = v0))))
  feasible := fun d x =>
    ((d.predictable x.price) ∧ (d.adapted x.work) ∧ ((d.pre x.work d.start) = 0)) ∧
    (∀ v0 : p.History, ((0 ≤ (x.price v0)) ∧ ((x.price v0) ≤ (d.marginal 0)) ∧ ((x.work v0) ≥ 0))) ∧
    (∀ v0 : p.History, ((x.work v0) = ((d.arrivalSumTo v0 (fun v1 : p.History => (if ((((d.usage (if ((x.price v1) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v1)))) - ((x.price v1) * (if ((x.price v1) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v1))))) - (d.waitCost (d.pre x.work v1))) ≥ 0) then (if ((x.price v1) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v1))) else 0))) - (d.timeIntegralTo v0 (fun v1 : p.History => (if ((d.pre x.work v1) > 0) then (1 : ℝ) else (0 : ℝ)))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.limitInferior (fun v0 : ℝ => ((d.expect d.rate (fun v1 : p.Omega => (d.arrivalSumTo (d.point v1 v0) (fun v2 : p.History => ((x.price v2) * (if ((((d.usage (if ((x.price v2) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v2)))) - ((x.price v2) * (if ((x.price v2) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v2))))) - (d.waitCost (d.pre x.work v2))) ≥ 0) then (if ((x.price v2) < (d.marginal d.cap)) then d.cap else (d.inverse (x.price v2))) else 0)))))) / v0)))
  sense := .max

end
end WholeReference
