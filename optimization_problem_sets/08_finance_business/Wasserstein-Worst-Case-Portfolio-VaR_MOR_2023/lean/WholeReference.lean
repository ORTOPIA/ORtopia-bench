import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- P0533 · 固定权重，最大化扰动分布的严格分位风险值。高斯假设只用于名义分布。公共原语给出 Borel 概率测度、矩条件、耦合积分、地面范数和实数集下确界。所有有限一阶矩的耦合均可作见证，按最小运输成本可达性核对 Wasserstein 一阶球。
structure Parameter where
  nAsset : Nat
  Coupling : Type

structure Input (p : Parameter) where
  weight : ((Fin p.nAsset) → ℝ)
  mean : ((Fin p.nAsset) → ℝ)
  covariance : ((Fin p.nAsset) → ((Fin p.nAsset) → ℝ))
  alpha : ℝ
  radius : ℝ
  groundNorm : (((Fin p.nAsset) → ℝ) → ℝ)
  isNorm : ((((Fin p.nAsset) → ℝ) → ℝ) → Prop)
  nominal : ((((Fin p.nAsset) → ℝ) → Prop) → ℝ)
  gaussian : (((Fin p.nAsset) → ℝ) → (((Fin p.nAsset) → ((Fin p.nAsset) → ℝ)) → (((((Fin p.nAsset) → ℝ) → Prop) → ℝ) → Prop)))
  borel : ((((Fin p.nAsset) → ℝ) → Prop) → Prop)
  probability : (((((Fin p.nAsset) → ℝ) → Prop) → ℝ) → Prop)
  finiteFirst : (((((Fin p.nAsset) → ℝ) → Prop) → ℝ) → Prop)
  jointProbability : (p.Coupling → Prop)
  finiteJointFirst : (p.Coupling → Prop)
  jointMass : (p.Coupling → ((((Fin p.nAsset) → ℝ) → (((Fin p.nAsset) → ℝ) → Prop)) → ℝ))
  jointIntegral : (p.Coupling → ((((Fin p.nAsset) → ℝ) → (((Fin p.nAsset) → ℝ) → ℝ)) → ℝ))
  infimum : ((ℝ → Prop) → ℝ)

structure Plan (p : Parameter) where
  mass : ((((Fin p.nAsset) → ℝ) → Prop) → ℝ)

abbrev Value (_ : Parameter) := ℝ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    ((p.nAsset > 0) ∧ (0 < d.alpha) ∧ (d.alpha < 1) ∧ (d.radius > 0) ∧ (d.isNorm d.groundNorm)) ∧
    ((∀ v0 : (Fin p.nAsset), ((d.weight v0) ≥ 0)) ∧ ((∑ v0 : (Fin p.nAsset), (d.weight v0)) = 1)) ∧
    (∀ v0 : (Fin p.nAsset), (∀ v1 : (Fin p.nAsset), ((d.covariance v0 v1) = (d.covariance v1 v0)))) ∧
    (∀ v0 : ((Fin p.nAsset) → ℝ), ((∃ v1 : (Fin p.nAsset), ((v0 v1) ≠ 0)) → ((∑ v1 : (Fin p.nAsset), (∑ v2 : (Fin p.nAsset), (((v0 v1) * (d.covariance v1 v2)) * (v0 v2)))) > 0))) ∧
    (d.gaussian d.mean d.covariance d.nominal)
  feasible := fun d x =>
    ((d.probability x.mass) ∧ (d.finiteFirst x.mass)) ∧
    (∃ v0 : p.Coupling, ((d.jointProbability v0) ∧ (d.finiteJointFirst v0) ∧ (∀ v1 : (((Fin p.nAsset) → ℝ) → Prop), ((d.borel v1) → (((d.jointMass v0 (fun v2 : ((Fin p.nAsset) → ℝ) => (fun _v3 : ((Fin p.nAsset) → ℝ) => (v1 v2)))) = (x.mass v1)) ∧ ((d.jointMass v0 (fun _v2 : ((Fin p.nAsset) → ℝ) => (fun v3 : ((Fin p.nAsset) → ℝ) => (v1 v3)))) = (d.nominal v1))))) ∧ ((d.jointIntegral v0 (fun v1 : ((Fin p.nAsset) → ℝ) => (fun v2 : ((Fin p.nAsset) → ℝ) => (d.groundNorm (fun v3 : (Fin p.nAsset) => ((v1 v3) - (v2 v3))))))) ≤ d.radius)))
  observe := fun _ x => x
  value := fun d x =>
    (d.infimum (fun v0 : ℝ => ((x.mass (fun v1 : ((Fin p.nAsset) → ℝ) => ((-(∑ v2 : (Fin p.nAsset), ((d.weight v2) * (v1 v2)))) < v0))) > (1 - d.alpha))))
  sense := .max

end
end WholeReference
