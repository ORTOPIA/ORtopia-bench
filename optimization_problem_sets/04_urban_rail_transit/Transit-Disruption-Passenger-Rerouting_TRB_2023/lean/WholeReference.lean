import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  times : Nat
  odPairs : Nat
  directions : Nat
  paths : Fin odPairs → Nat
abbrev H (p : Parameter) := Fin p.times
abbrev K (p : Parameter) := Fin p.odPairs
abbrev D (p : Parameter) := H p × K p
abbrev J (p : Parameter) := Fin p.directions
abbrev R {p : Parameter} (k : K p) := Fin (p.paths k)
structure Input (p : Parameter) where
  nominal : D p → ℝ
  upper : D p → ℝ
  lower : D p → ℝ
  timeUpper : H p → ℝ
  timeLower : H p → ℝ
  aggregate : H p → D p → ℝ
  deviation : D p → J p → ℝ
  response : H p → (k : K p) → R k → D p → ℝ
  radius : ℝ
  totalRatio : ℝ
  referenceFlow : H p → (k : K p) → R k → ℝ
  marginal : H p → (k : K p) → R k → ℝ
  referenceCost : ℝ
structure Plan (p : Parameter) where
  share : H p → (k : K p) → R k → ℝ
  odUpper : D p → ℝ
  odLower : D p → ℝ
  timeUpper : H p → ℝ
  timeLower : H p → ℝ
  totalWeight : ℝ
  sensitivity : Fin 6 → J p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def aggDeviation {p : Parameter} (d : Input p) (t : H p) (j : J p) : ℝ :=
  ∑ i, d.aggregate t i * d.deviation i j
private def aggNominal {p : Parameter} (d : Input p) (t : H p) : ℝ :=
  ∑ i, d.aggregate t i * d.nominal i
private def euclidean {p : Parameter} (f : J p → ℝ) : ℝ :=
  Classical.epsilon (fun v : ℝ => 0 ≤ v ∧ v*v = ∑ j, (f j)^2)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.radius
  feasible := fun d x =>
    (∀ j, x.sensitivity 1 j = (∑ i, d.deviation i j * x.odUpper i) ∧
      x.sensitivity 2 j = -(∑ i, d.deviation i j * x.odLower i) ∧
      x.sensitivity 3 j = (∑ t, aggDeviation d t j * x.timeUpper t) ∧
      x.sensitivity 4 j = -(∑ t, aggDeviation d t j * x.timeLower t) ∧
      x.sensitivity 5 j = (∑ i, d.deviation i j) * x.totalWeight ∧
      (∑ a, x.sensitivity a j) = ∑ t, ∑ k, ∑ r,
        (∑ i, d.response t k r i * d.deviation i j) * x.share t k r) ∧
    (∀ i, 0 ≤ x.odUpper i ∧ 0 ≤ x.odLower i) ∧ (∀ t, 0 ≤ x.timeUpper t ∧ 0 ≤ x.timeLower t) ∧
    0 ≤ x.totalWeight ∧ (∀ t k, (∑ r, x.share t k r) = 1) ∧
    (∀ t k r, 0 ≤ x.share t k r ∧ x.share t k r ≤ 1)
  observe := fun _ x => x
  value := fun d x => (∑ t, ∑ k, ∑ r, d.marginal t k r *
      (d.nominal (t,k) * x.share t k r - d.referenceFlow t k r)) +
    d.radius * euclidean (x.sensitivity 0) +
    (∑ i, ((d.upper i - d.nominal i) * x.odUpper i + (d.nominal i - d.lower i) * x.odLower i)) +
    (∑ t, ((d.timeUpper t - aggNominal d t) * x.timeUpper t + (aggNominal d t - d.timeLower t) * x.timeLower t)) +
    (d.totalRatio - 1) * (∑ i, d.nominal i) * x.totalWeight + d.referenceCost
  sense := .min
end
end WholeReference
