import ModelJudge
import Mathlib.Data.Real.Basic

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable

-- P0513 · 决策是累计支付及终止时刻，允许永不终止。Stop 含无穷，discount 在无穷取零。共享支付分解、可测性、泊松过程的受控期望和截止终止时的折现积分。以所有可预测努力偏离核对激励约束，并计入终止后的基准收入。
structure Parameter where
  Hist : Type
  Omega : Type
  Stop : Type

structure Input (p : Parameter) where
  baseRate : ℝ
  fullRate : ℝ
  reward : ℝ
  rate : ℝ
  rho : ℝ
  effortCost : ℝ
  full : (p.Hist → ℝ)
  predictable : ((p.Hist → ℝ) → Prop)
  adapted : ((p.Hist → ℝ) → Prop)
  decomposes : ((p.Hist → ℝ) → Prop)
  stopping : ((p.Omega → p.Stop) → Prop)
  flow : ((p.Hist → ℝ) → (p.Hist → ℝ))
  impulse : ((p.Hist → ℝ) → (p.Hist → ℝ))
  discount : (ℝ → (p.Stop → ℝ))
  discountedEvents : (ℝ → (p.Stop → (p.Omega → ℝ)))
  discountedPayments : (ℝ → (p.Stop → ((p.Hist → ℝ) → (p.Omega → ℝ))))
  discountedWork : (ℝ → (p.Stop → ((p.Hist → ℝ) → (p.Omega → ℝ))))
  expect : ((p.Hist → ℝ) → ((p.Omega → ℝ) → ℝ))

structure Plan (p : Parameter) where
  paid : (p.Hist → ℝ)
  termination : (p.Omega → p.Stop)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (d.baseRate ≥ 0) ∧
    (d.fullRate > d.baseRate) ∧
    (d.rate > 0) ∧
    (d.rho ≥ d.rate) ∧
    (d.effortCost ≥ 0) ∧
    ((d.effortCost / (d.fullRate - d.baseRate)) ≤ d.reward) ∧
    (∀ v0 : p.Hist, ((d.full v0) = d.fullRate))
  feasible := fun d x =>
    (d.adapted x.paid) ∧
    (d.decomposes x.paid) ∧
    (d.stopping x.termination) ∧
    (∀ v0 : p.Hist, (((d.impulse x.paid v0) ≥ 0) ∧ ((d.flow x.paid v0) ≥ 0))) ∧
    (∀ v0 : (p.Hist → ℝ), (((d.predictable v0) ∧ (∀ v1 : p.Hist, (((v0 v1) = d.baseRate) ∨ ((v0 v1) = d.fullRate)))) → ((d.expect v0 (fun v1 : p.Omega => ((d.discountedPayments d.rho (x.termination v1) x.paid v1) - (d.effortCost * (d.discountedWork d.rho (x.termination v1) (fun v2 : p.Hist => (if ((v0 v2) = d.fullRate) then 1 else 0)) v1))))) ≤ (d.expect d.full (fun v1 : p.Omega => ((d.discountedPayments d.rho (x.termination v1) x.paid v1) - (d.effortCost * (d.discountedWork d.rho (x.termination v1) (fun v2 : p.Hist => (if ((d.full v2) = d.fullRate) then 1 else 0)) v1))))))))
  observe := fun _ x => x
  value := fun d x =>
    (d.expect d.full (fun v0 : p.Omega => (((d.reward * (d.discountedEvents d.rate (x.termination v0) v0)) - (d.discountedPayments d.rate (x.termination v0) x.paid v0)) + ((((d.discount d.rate (x.termination v0)) * d.baseRate) * d.reward) / d.rate))))
  sense := .max

end
end WholeReference
