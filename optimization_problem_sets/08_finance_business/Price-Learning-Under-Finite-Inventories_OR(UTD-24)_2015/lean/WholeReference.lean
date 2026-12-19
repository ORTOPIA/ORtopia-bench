import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0517 · 沿用原有证书的策略和报价、成交及库存轨迹表示。跨季报价只用历史前缀，季初重置库存。给定真实需求参数与链接函数，用独立均匀抽样表示伯努利购买，库存为零时没有成交。
structure Parameter where
  nSeason : Nat
  nPeriod : Nat
  Hist : Type
  Omega : Type

structure Input (p : Parameter) where
  capacity : Nat
  low : ℝ
  high : ℝ
  intercept : ℝ
  slope : ℝ
  lowIntercept : ℝ
  highIntercept : ℝ
  lowSlope : ℝ
  highSlope : ℝ
  link : (ℝ → ℝ)
  uniformDraw : (p.Omega → (Nat → ℝ))
  history : (Nat → ((Nat → ℝ) → ((Nat → Prop) → p.Hist)))
  expect : ((p.Omega → ℝ) → ℝ)
  almostSure : ((p.Omega → Prop) → Prop)

structure Plan (p : Parameter) where
  rule : (p.Hist → ℝ)
  quoted : (p.Omega → (Nat → ℝ))
  sold : (p.Omega → (Nat → Prop))
  stock : (p.Omega → (Nat → Nat))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nSeason > 0) ∧
    (p.nPeriod > 0) ∧
    (d.capacity > 0) ∧
    (d.low > 0) ∧
    (d.high > d.low) ∧
    (d.lowIntercept < d.intercept) ∧
    (d.intercept < d.highIntercept) ∧
    (d.lowSlope < d.slope) ∧
    (d.slope < d.highSlope) ∧
    (d.highSlope < 0) ∧
    (∀ v0 : ℝ, (((d.low ≤ v0) ∧ (v0 ≤ d.high)) → ((0 < (d.link (d.intercept + (d.slope * v0)))) ∧ ((d.link (d.intercept + (d.slope * v0))) < 1))))
  feasible := fun d x =>
    (∀ v0 : p.Hist, ((d.low ≤ (x.rule v0)) ∧ ((x.rule v0) ≤ d.high))) ∧
    (∀ v0 : p.Omega, (∀ v1 : Nat, ((v1 < (p.nSeason * p.nPeriod)) → ((x.quoted v0 v1) = (x.rule (d.history v1 (fun v2 : Nat => (if (v2 < v1) then (x.quoted v0 v2) else 0)) (fun v2 : Nat => ((v2 < v1) ∧ (x.sold v0 v2))))))))) ∧
    (d.almostSure (fun v0 : p.Omega => (∀ v1 : (Fin p.nSeason), (((x.stock v0 ((Fin.val v1) * p.nPeriod)) = d.capacity) ∧ (∀ v2 : (Fin p.nPeriod), (((x.sold v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))) ↔ (((x.stock v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))) > 0) ∧ ((d.uniformDraw v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))) < (d.link (d.intercept + (d.slope * (x.quoted v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))))))))) ∧ ((((Fin.val v2) + 1) < p.nPeriod) → ((x.stock v0 ((((Fin.val v1) * p.nPeriod) + (Fin.val v2)) + 1)) = ((x.stock v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))) - (if (x.sold v0 (((Fin.val v1) * p.nPeriod) + (Fin.val v2))) then 1 else 0))))))))))
  observe := fun _ x => x
  value := fun d x =>
    (∑ v0 : (Fin p.nSeason), (∑ v1 : (Fin p.nPeriod), (d.expect (fun v2 : p.Omega => (if (x.sold v2 (((Fin.val v0) * p.nPeriod) + (Fin.val v1))) then (x.quoted v2 (((Fin.val v0) * p.nPeriod) + (Fin.val v1))) else 0)))))
  sense := .max

end
end WholeReference
