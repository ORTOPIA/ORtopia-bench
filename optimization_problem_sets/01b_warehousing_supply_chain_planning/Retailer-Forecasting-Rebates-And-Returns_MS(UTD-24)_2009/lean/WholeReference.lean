import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

-- false selects the single offer (OBJ-N), true the forecasting menu (OBJ-F).
abbrev Parameter := Bool
structure Market where
  retail : ℝ
  cost : ℝ
  forecastingCost : ℝ
  probabilityHigh : ℝ
  cdf : Bool → ℝ → ℝ
abbrev Input (_ : Parameter) := Market
structure Contract where
  amount : ℝ
  rebate : ℝ
  transfer : ℝ
def domain (x : Contract) := 0 ≤ x.amount ∧ 0 ≤ x.rebate ∧ 0 ≤ x.transfer
abbrev Plan : Parameter → Type
  | true => Contract × Contract -- high and low offers
  | false => Contract
abbrev Value (_ : Parameter) := ℝ

-- For nonnegative D, E[min(q,D)] is the integral of 1-F over [0,q].
-- For a decreasing bounded integrand the dyadic right sums rise to that integral.
def units (cdf : ℝ → ℝ) (q : ℝ) : ℝ :=
  sSup (Set.range fun n : Nat => let bins : Nat := 2^n
                                 let width := q/(bins:ℝ)
                                 width * ∑ i ∈ Finset.range bins, (1-cdf ((i+1:ℝ)*width)))
def mixture (d : Market) (high low : ℝ) := d.probabilityHigh*high+(1-d.probabilityHigh)*low
def sales (d : Market) (signal : Option Bool) (q : ℝ) : ℝ :=
  match signal with
  | none => mixture d (units (d.cdf true) q) (units (d.cdf false) q)
  | some s => units (d.cdf s) q
def retailer (d : Market) (s : Option Bool) (x : Contract) :=
  (d.retail+x.rebate)*sales d s x.amount-x.transfer
def producer (d : Market) (s : Option Bool) (x : Contract) :=
  x.transfer-d.cost*x.amount-x.rebate*sales d s x.amount

def distribution (f : ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ f z ∧ f z ≤ 1 ∧ (z < 0 → f z=0)) ∧ Monotone f ∧
  (∀ z e : ℝ, 0 < e → ∃ h : ℝ, 0 < h ∧ ∀ y, z ≤ y → y < z+h → |f y-f z| < e) ∧
  (∀ e : ℝ, 0 < e → ∃ z, 1-e < f z)

def feasible (d : Market) : (p : Parameter) → Plan p → Prop
  | false,x => domain x ∧ 0 ≤ retailer d none x ∧
    mixture d (max (retailer d (some true) x) 0) (max (retailer d (some false) x) 0) -
      d.forecastingCost ≤ retailer d none x
  | true,(hi,lo) =>
    let u := retailer d (some true) hi
    let v := retailer d (some false) lo
    let prior := mixture d u v-d.forecastingCost
    domain hi ∧ domain lo ∧ retailer d (some true) lo ≤ u ∧ retailer d (some false) hi ≤ v ∧
    0 ≤ u ∧ 0 ≤ v ∧ retailer d none hi ≤ prior ∧ retailer d none lo ≤ prior ∧ 0 ≤ prior

def objective (d : Market) : (p : Parameter) → Plan p → ℝ
  | false,x => producer d none x
  | true,(hi,lo) => mixture d (producer d (some true) hi) (producer d (some false) lo)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.probabilityHigh ∧ d.probabilityHigh ≤ 1 ∧ (∀ s, distribution (d.cdf s)) ∧
    ∀ z, 0 ≤ z → d.cdf true z ≤ d.cdf false z
  feasible := fun d x => feasible d p x
  observe := fun _ x => x
  value := fun d x => objective d p x
  sense := .max

end
end WholeReference
