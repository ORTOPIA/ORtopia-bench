import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  centers : Nat
  regions : Nat
  groups : Nat
  kinds : Nat
  vehicles : Nat

structure Input (p : Parameter) where
  regionGroup : Fin p.regions → Fin p.groups
  demand : Fin p.regions → Fin p.kinds → ℝ
  stock : Fin p.centers → Fin p.kinds → ℝ
  volume : Fin p.kinds → ℝ
  capacity : Fin p.vehicles → ℝ
  trips : Fin p.centers → Fin p.vehicles → Nat
  setup : Fin p.centers → Fin p.kinds → ℝ
  elapsed : Fin p.regions → ℝ
  transit : Fin p.centers → Fin p.regions → Fin p.kinds → ℝ
  urgency : Fin p.groups → ℝ
  lowCoverage : Fin p.groups → ℝ
  highCoverage : Fin p.groups → ℝ
  lowCost : Fin p.groups → ℝ
  highCost : Fin p.groups → ℝ
  coverageWeight : ℝ
  costWeight : ℝ

abbrev Plan (p : Parameter) := Fin p.centers → Fin p.regions → Fin p.kinds → ℝ
abbrev Value (_ : Parameter) := ℝ

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ i k, 0 ≤ d.demand i k) ∧ (∀ m k, 0 ≤ d.stock m k) ∧
  (∀ g, d.lowCoverage g < d.highCoverage g ∧ d.lowCost g < d.highCost g) ∧
  0 ≤ d.coverageWeight ∧ 0 ≤ d.costWeight ∧ d.coverageWeight + d.costWeight = 1 ∧
  (∑ g, d.urgency g) ≠ 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ m i k, 0 ≤ x m i k) ∧ (∀ i k, (∑ m, x m i k) ≤ d.demand i k) ∧
  (∀ m k, (∑ i, x m i k) ≤ d.stock m k) ∧
  (∀ m, (∑ i, ∑ k, d.volume k * x m i k) ≤ ∑ v, d.capacity v * d.trips m v)

def groupScore {p : Parameter} (d : Input p) (x : Plan p) (g : Fin p.groups) : ℝ :=
  let demand := ∑ i, if d.regionGroup i = g then ∑ k, d.demand i k else 0
  let allocation := ∑ i, if d.regionGroup i = g then ∑ m, ∑ k, x m i k else 0
  let cost := ∑ i, if d.regionGroup i = g then
    ∑ m, ∑ k, (d.setup m k * d.elapsed i + d.transit m i k) * x m i k else 0
  if 0 < demand then
    d.urgency g / (∑ h, d.urgency h) *
      (d.coverageWeight * (allocation / demand - d.lowCoverage g) / (d.highCoverage g - d.lowCoverage g)
       - d.costWeight * (cost - d.lowCost g) / (d.highCost g - d.lowCost g))
  else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ g, groupScore d x g
  sense := .max

end
end WholeReference
