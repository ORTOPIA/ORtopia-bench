import ModelJudge
import Mathlib.Probability.Distributions.Gaussian

namespace BoundedPricing
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory
structure Input where
  rate : ℝ
  lower : ℝ
  upper : ℝ
  density : ℝ → ℝ -- valuation density on [lower,upper]
  inverse : ℝ → ℝ -- inverse CDF on [0,1], checked including the endpoints
  duration : ℝ
def cdf (d : Input) (x : ℝ) := ∫ u in Set.Icc d.lower x, d.density u
def boundedLaw (d : Input) :=
  0<d.rate ∧ 0 ≤ d.lower ∧ d.lower < d.upper ∧ 0 ≤ d.duration ∧
  Measurable d.density ∧ IntegrableOn d.density (Set.Icc d.lower d.upper) ∧
  (∀ x ∈ Set.Icc d.lower d.upper, 0<d.density x) ∧ cdf d d.upper=1 ∧
  ∀ a ∈ Set.Icc (0:ℝ) 1, d.inverse a ∈ Set.Icc d.lower d.upper ∧ cdf d (d.inverse a)=a ∧
    ∀ x ∈ Set.Icc d.lower d.upper, cdf d x=a → x=d.inverse a
structure IssuedPath where
  cumulative : ℝ → ℝ
  purchase : ℝ → ℝ
-- The indefinite-integral criterion is the fundamental theorem for absolutely
-- continuous paths. A bounded measurable density makes the path 1-Lipschitz
-- on the whole nonnegative half-line and is its a.e. derivative there.
def pathOK (t : ℝ) (a : IssuedPath) :=
  a.cumulative t=0 ∧ Measurable (fun x => if 0 ≤ x then a.purchase x else 0) ∧
  (∀ x : ℝ, 0 ≤ x → a.purchase x ∈ Set.Icc (0:ℝ) 1) ∧
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → a.cumulative v-a.cumulative u = ∫ x in Set.Icc u v, a.purchase x
def integral (d : Input) (continuation : ℝ → ℝ) (t : ℝ) (a : IssuedPath) :=
  ∫ s in Set.Icc 0 t, d.rate*Real.exp (d.rate*a.cumulative s)*a.purchase s*
    (d.inverse (1-a.purchase s)+continuation s)
def optimum (d : Input) : Nat → ℝ → ℝ
  | 0,_ => 0
  | n+1,t => sSup {v : ℝ | ∃ a, pathOK t a ∧ v=integral d (optimum d n) t a}
def model (lowerInventory : Nat) : ModelJudge.Model Input (ℝ → ℝ) ℝ where
  Raw := fun _ => IssuedPath
  accepts := boundedLaw
  feasible := fun d a => pathOK d.duration a
  observe := fun _ a s => if 0 ≤ s then a.cumulative s else 0
  value := fun d a => integral d (optimum d lowerInventory) d.duration a
  sense := .max
theorem zeroInventory (d : Input) (t : ℝ) : optimum d 0 t=0 := rfl
theorem zeroDuration (d : Input) (f : ℝ → ℝ) (a : IssuedPath) : integral d f 0 a=0 := by
  simp [integral]

end
end BoundedPricing
