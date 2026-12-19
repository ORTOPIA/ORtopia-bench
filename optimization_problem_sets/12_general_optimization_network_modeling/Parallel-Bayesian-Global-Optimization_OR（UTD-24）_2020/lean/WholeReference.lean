import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0537 · 比较论文外层的可行设计和真实函数值。可行域、可投影性、给定函数和高斯过程先验由双方共享。个别批次如何选择及调用额度属于搜索过程，不以期望改进代替外层目标，也不由整模检查验证调用日志。
structure Parameter where
  nDim : Nat
  nRecord : Nat

structure Input (p : Parameter) where
  inDomain : (((Fin p.nDim) → ℝ) → Prop)
  response : (((Fin p.nDim) → ℝ) → ℝ)
  priorMean : (((Fin p.nDim) → ℝ) → ℝ)
  covariance : (((Fin p.nDim) → ℝ) → (((Fin p.nDim) → ℝ) → ℝ))
  observed : ((Fin p.nRecord) → ((Fin p.nDim) → ℝ))
  measured : ((Fin p.nRecord) → ℝ)
  budget : Nat
  batchSize : Nat
  project : (((Fin p.nDim) → ℝ) → ((Fin p.nDim) → ℝ))
  positiveSemidefinite : ((((Fin p.nDim) → ℝ) → Prop) → ((((Fin p.nDim) → ℝ) → (((Fin p.nDim) → ℝ) → ℝ)) → Prop))

structure Plan (p : Parameter) where
  design : ((Fin p.nDim) → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nDim > 0) ∧ (d.batchSize > 0)) ∧
    (∀ v0 : ((Fin p.nDim) → ℝ), ((d.inDomain (d.project v0)) ∧ (∀ v1 : ((Fin p.nDim) → ℝ), ((d.inDomain v1) → ((∑ v2 : (Fin p.nDim), (((v0 v2) - ((d.project v0) v2)) ^ (2 : Nat))) ≤ (∑ v2 : (Fin p.nDim), (((v0 v2) - (v1 v2)) ^ (2 : Nat)))))))) ∧
    (d.positiveSemidefinite d.inDomain d.covariance) ∧
    (∀ v0 : ((Fin p.nDim) → ℝ), (∀ v1 : ((Fin p.nDim) → ℝ), (((d.inDomain v0) ∧ (d.inDomain v1)) → ((d.covariance v0 v1) = (d.covariance v1 v0))))) ∧
    (∀ v0 : (Fin p.nRecord), ((d.inDomain (d.observed v0)) ∧ ((d.measured v0) = (d.response (d.observed v0))))) ∧
    (∀ v0 : (Fin p.nRecord), (∀ v1 : (Fin p.nRecord), ((v0 ≠ v1) → ((d.observed v0) ≠ (d.observed v1)))))
  feasible := fun d x =>
    (d.inDomain x.design)
  observe := fun _ x => x
  value := fun d x =>
    (d.response x.design)
  sense := .min

end
end WholeReference
