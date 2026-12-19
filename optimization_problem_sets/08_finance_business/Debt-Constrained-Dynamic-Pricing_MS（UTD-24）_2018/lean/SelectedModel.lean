import ModelJudge
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Algebra.BigOperators.Fin

namespace DebtPricingScopes
open MeasureTheory
open scoped BigOperators ENNReal Classical
noncomputable section
/- Complete history-adapted policy objective. All prices are real even when
the allowed upper endpoint is infinite. The nonnegative expected equity
value may itself be infinite, so it is evaluated by the Lebesgue integral.
The last inventory can follow the Bellman sale rule, be held unchanged, or be
provided as a causal final-transition convention. -/
inductive Endpoint | finalSale | hold | supplied
structure Parameter where
  periods : Nat
abbrev T (p : Parameter) := Fin p.periods
abbrev Path (p : Parameter) := T p → ℝ
structure Input (p : Parameter) where
  units : Nat
  debt : ℝ
  minimum : ℝ
  maximum : Option ℝ
  single : Measure ℝ
  joint : Measure (Path p)
  finalInventory : Nat → ℝ → ℝ → Nat
structure Policy (p : Parameter) where
  price : T p → Path p → ℝ
private def permitted {p : Parameter} (d : Input p) (z : ℝ) :=
  d.minimum≤z ∧ ∀ b, d.maximum=some b → z≤b
private def prior {p : Parameter} (t : T p) (w : Path p) : Path p :=
  fun k => if k < t then w k else 0
private def inventory {p : Parameter} (d : Input p) (u : Policy p) (t : T p) (w : Path p) : Nat :=
  d.units - ∑ k : T p, if k<t ∧ u.price k w≤w k then 1 else 0
private def sold {p : Parameter} (g : Endpoint) (d : Input p) (u : Policy p) (t : T p) (w : Path p) : ℝ :=
  let stock := inventory d u t w
  let next := if t.val+1 < p.periods then stock-(if u.price t w≤w t then 1 else 0) else
       match g with
       | .finalSale => stock-(if u.price t w≤w t then 1 else 0)
       | .hold => stock
       | .supplied => d.finalInventory stock (u.price t w) (w t)
  (stock : ℝ)-(next : ℝ)
private def payoff {p : Parameter} (g : Endpoint) (d : Input p) (u : Policy p) (w : Path p) : ℝ :=
  max 0 ((∑ t : T p, u.price t w*sold g d u t w)-d.debt)
private def base {p : Parameter} (d : Input p) : Prop :=
  0<p.periods ∧ (∀ b, d.maximum=some b → d.minimum≤b) ∧
  IsProbabilityMeasure d.single ∧ IsProbabilityMeasure d.joint ∧
  (∀ z, d.minimum<z → (∀ b, d.maximum=some b → z<b) → 0<d.single (Set.Ici z)) ∧
  ∀ H : T p → Set ℝ, (∀ t, MeasurableSet (H t)) →
    d.joint {w | ∀ t, w t ∈ H t}=∏ t, d.single (H t)
def model (g : Endpoint) (p : Parameter) : ModelJudge.Model (Input p) (Policy p) ℝ≥0∞ where
  Raw := fun _ => Policy p
  accepts := fun d => base d ∧ (match g with
    | .supplied => Measurable (fun z : Nat × ℝ × ℝ => d.finalInventory z.1 z.2.1 z.2.2)
    | _ => True)
  feasible := fun d u => ∀ t, @Measurable _ _ (MeasurableSpace.comap (prior t) inferInstance) _ (u.price t) ∧
                         ∀ w, permitted d (u.price t w)
  observe := fun _ u => u
  value := fun d u => ∫⁻ w, ENNReal.ofReal (payoff g d u w) ∂d.joint
  sense := .max
end
end DebtPricingScopes
