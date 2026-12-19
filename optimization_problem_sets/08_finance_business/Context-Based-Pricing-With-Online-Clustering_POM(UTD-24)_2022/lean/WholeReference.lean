import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0518 · 对全体商品先挂牌，再按顾客查看的商品计期望收入。Hist 包含当期情境及过往反馈，不包含当期查看或购买。期望依赖报价策略，共享真实簇和参数、搜索与情境分布及购买链接函数。直接核对簇内同质与簇间分离条件。
structure Parameter where
  nPeriod : Nat
  nItem : Nat
  nDim : Nat
  nCluster : Nat
  Hist : Type
  Omega : Type

structure Input (p : Parameter) where
  low : ℝ
  high : ℝ
  gap : ℝ
  bound : ℝ
  link : (ℝ → ℝ)
  viewProb : ((Fin p.nItem) → ℝ)
  bias : ((Fin p.nItem) → ℝ)
  slope : ((Fin p.nItem) → ℝ)
  coeff : ((Fin p.nItem) → ((Fin p.nDim) → ℝ))
  cluster : ((Fin p.nItem) → (Fin p.nCluster))
  openingInfo : (p.Omega → ((Fin p.nPeriod) → p.Hist))
  view : (p.Omega → ((Fin p.nPeriod) → (Fin p.nItem)))
  context : (p.Omega → ((Fin p.nPeriod) → ((Fin p.nItem) → ((Fin p.nDim) → ℝ))))
  expect : ((p.Hist → ((Fin p.nItem) → ℝ)) → ((p.Omega → ℝ) → ℝ))

structure Plan (p : Parameter) where
  menu : (p.Hist → ((Fin p.nItem) → ℝ))

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (p.nPeriod > 0) ∧
    (p.nItem > 0) ∧
    (p.nCluster > 0) ∧
    (d.low ≥ 0) ∧
    (d.low < d.high) ∧
    (d.gap > 0) ∧
    (d.bound ≥ 0) ∧
    (∀ v0 : (Fin p.nItem), ((d.viewProb v0) > 0)) ∧
    ((∑ v0 : (Fin p.nItem), (d.viewProb v0)) = 1) ∧
    (∀ v0 : (Fin p.nCluster), (∃ v1 : (Fin p.nItem), ((d.cluster v1) = v0))) ∧
    (∀ v0 : (Fin p.nItem), (((((d.bias v0) ^ (2 : Nat)) + ((d.slope v0) ^ (2 : Nat))) + (∑ v1 : (Fin p.nDim), ((d.coeff v0 v1) ^ (2 : Nat)))) ≤ (d.bound ^ (2 : Nat)))) ∧
    (∀ v0 : (Fin p.nItem), (∀ v1 : (Fin p.nItem), (if ((d.cluster v0) = (d.cluster v1)) then ((((((d.bias v0) - (d.bias v1)) ^ (2 : Nat)) + (((d.slope v0) - (d.slope v1)) ^ (2 : Nat))) + (∑ v2 : (Fin p.nDim), (((d.coeff v0 v2) - (d.coeff v1 v2)) ^ (2 : Nat)))) = 0) else ((((((d.bias v0) - (d.bias v1)) ^ (2 : Nat)) + (((d.slope v0) - (d.slope v1)) ^ (2 : Nat))) + (∑ v2 : (Fin p.nDim), (((d.coeff v0 v2) - (d.coeff v1 v2)) ^ (2 : Nat)))) ≥ (d.gap ^ (2 : Nat)))))) ∧
    (∀ v0 : p.Omega, (∀ v1 : (Fin p.nPeriod), (∀ v2 : (Fin p.nItem), ((∑ v3 : (Fin p.nDim), ((d.context v0 v1 v2 v3) ^ (2 : Nat))) ≤ 1))))
  feasible := fun d x =>
    (∀ v0 : p.Hist, (∀ v1 : (Fin p.nItem), ((d.low ≤ (x.menu v0 v1)) ∧ ((x.menu v0 v1) ≤ d.high))))
  observe := fun _ x => x
  value := fun d x =>
    (∑ v0 : (Fin p.nPeriod), (d.expect x.menu (fun v1 : p.Omega => ((x.menu (d.openingInfo v1 v0) (d.view v1 v0)) * (d.link (((d.bias (d.view v1 v0)) + (∑ v2 : (Fin p.nDim), ((d.coeff (d.view v1 v0) v2) * (d.context v1 v0 (d.view v1 v0) v2)))) + ((d.slope (d.view v1 v0)) * (x.menu (d.openingInfo v1 v0) (d.view v1 v0)))))))))
  sense := .max

end
end WholeReference
