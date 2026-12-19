import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

abbrev Parameter := Unit
structure Data where
  initial : ℝ
  ceilingPrice : ℝ
  memory : ℝ
  discount : ℝ
  intercept : ℝ
  slope : ℝ
  gain : ℝ
  loss : ℝ
abbrev Input (_ : Parameter) := Data
abbrev Plan (_ : Parameter) := Nat → ℝ
abbrev Value (_ : Parameter) := ℝ

def valid (d : Data) : Prop :=
  0 ≤ d.initial ∧ d.initial ≤ d.ceilingPrice ∧
  0 ≤ d.memory ∧ d.memory < 1 ∧ 0 ≤ d.discount ∧ d.discount < 1 ∧
  0 < d.intercept ∧ 0 < d.slope ∧ 0 ≤ d.gain ∧ 0 ≤ d.loss ∧ d.loss < d.gain ∧
  d.ceilingPrice ≤ d.intercept / (d.slope + d.loss) ∧ d.intercept / (2*d.slope) ≤ d.ceilingPrice

def referencePrice (d : Data) (price : Nat → ℝ) : Nat → ℝ
  | 0 => d.initial
  | t+1 => d.memory * referencePrice d price t + (1-d.memory)*price t

def demand (d : Data) (r p : ℝ) : ℝ :=
  d.intercept - d.slope*p + d.gain * max (r-p) 0 + d.loss * min (r-p) 0

def partialProfit (d : Data) (price : Nat → ℝ) (n : Nat) : ℝ :=
  ∑ t : Fin n, d.discount^t.val * price t.val * demand d (referencePrice d price t.val) (price t.val)

-- The input ceiling guarantees nonnegative demand on the price box; period
-- profits are bounded there. Thus the discounted series is the supremum of
-- its finite prefix sums for every feasible price sequence, including γ=0.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Nat → ℝ
  accepts := valid
  feasible := fun d x => ∀ t, 0 ≤ x t ∧ x t ≤ d.ceilingPrice
  observe := fun _ x => x
  value := fun d x => sSup (Set.range (partialProfit d x))
  sense := .max

end
end WholeReference
