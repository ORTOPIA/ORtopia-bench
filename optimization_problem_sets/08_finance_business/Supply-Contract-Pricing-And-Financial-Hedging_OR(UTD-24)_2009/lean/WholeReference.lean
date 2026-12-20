import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

open MeasureTheory
structure Parameter where
  Outcome : Type
  allEvents : MeasurableSpace Outcome
attribute [instance] Parameter.allEvents

structure Input (p : Parameter) where
  -- Fixed martingale law at the time-zero negotiation.
  law : Measure p.Outcome
  market : ℝ → p.Outcome → ℝ
  size : p.Outcome → ℝ
  cost : ℝ → ℝ
  forecast : ℝ → p.Outcome → ℝ
  finish : ℝ
  procurement : ℝ
  budget : ℝ
  slope : ℝ
def history {p : Parameter} (d : Input p) (t : ℝ) : MeasurableSpace p.Outcome :=
  ⨆ s : {s : ℝ // 0 ≤ s ∧ s ≤ t}, MeasurableSpace.comap (d.market s.val) inferInstance
structure Plan (p : Parameter) where
  price : p.Outcome → ℝ
  multiplier : ℝ
-- Record expected profit on each time-zero event. For integrable profits,
-- equality on these events is exactly equality of conditional means a.s.
-- Keeping the event masses avoids choosing versions on null sets.
abbrev Value (p : Parameter) := Set p.Outcome → ℝ
def ordered {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) : ℝ :=
  max 0 ((d.forecast d.procurement w-x.price w*(1+x.multiplier))/(2*d.slope))
def payment {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) :=
  x.price w * ordered d x w
def profit {p : Parameter} (d : Input p) (x : Plan p) (w : p.Outcome) :=
  (x.price w-d.cost d.procurement) * ordered d x w

def validInput {p : Parameter} (d : Input p) : Prop :=
  IsProbabilityMeasure d.law ∧ 0 < d.finish ∧ 0 ≤ d.procurement ∧ d.procurement ≤ d.finish ∧ 0 < d.slope ∧
  (∀ w, 0 ≤ d.size w) ∧ Measurable d.size ∧ Integrable d.size d.law ∧
  ¬@Measurable _ _ (history d d.finish) _ d.size ∧
  (∀ t, 0 ≤ t → t ≤ d.finish →
    @Measurable _ _ (history d t) _ (d.forecast t) ∧ Integrable (d.forecast t) d.law ∧
    (∀ w, d.cost t ≤ d.forecast t w) ∧
    (∀ a : Set p.Outcome, @MeasurableSet _ (history d t) a →
      (∫ w in a, d.forecast t w ∂d.law) = ∫ w in a, d.size w ∂d.law) ∧
    Measurable (d.market t) ∧ Integrable (d.market t) d.law) ∧
  (∀ s t, 0 ≤ s → s ≤ t → t ≤ d.finish → d.cost s ≤ d.cost t ∧
    ∀ a : Set p.Outcome, @MeasurableSet _ (history d s) a →
      (∫ w in a, d.market t w ∂d.law) = ∫ w in a, d.market s w ∂d.law) ∧
  -- Under independence every conditional mean would be constant; the paper's
  -- primitive demand and returns are dependent even if a particular conditional mean is flat.
  ¬(∀ a : Set p.Outcome, @MeasurableSet _ (history d d.finish) a → ∀ b : Set ℝ, MeasurableSet b →
     d.law (a ∩ d.size ⁻¹' b) = d.law a * d.law (d.size ⁻¹' b))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := validInput
  feasible := fun d x => 0 ≤ x.multiplier ∧ (∀ w, 0 ≤ x.price w) ∧
    @Measurable _ _ (history d d.procurement) _ x.price ∧ Integrable (payment d x) d.law ∧
    Integrable (profit d x) d.law ∧
    ∀ a : Set p.Outcome, @MeasurableSet _ (history d 0) a →
      (∫ w in a, payment d x w ∂d.law) ≤ ∫ _w in a, d.budget ∂d.law
  observe := fun _ x => x
  value := fun d x a => by
    classical
    exact if @MeasurableSet _ (history d 0) a then ∫ w in a, profit d x w ∂d.law else 0
  sense := .max

end
end WholeReference
