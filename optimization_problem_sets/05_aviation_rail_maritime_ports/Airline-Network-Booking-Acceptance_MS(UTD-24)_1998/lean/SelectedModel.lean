import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Algebra.BigOperators.Fin

namespace AdaptedBookingScopes
open MeasureTheory
open scoped BigOperators Classical
noncomputable section
inductive Information | startingHorizon | printedHorizon
inductive ConditionalLaw | probabilityLaw | literalOnDefinedArguments
inductive DataScope | paper | uniformDescription
structure Parameter where
  legs : Nat
  itineraries : Nat
  decisions : Nat
  knownPeriods : Nat
abbrev I (p : Parameter) := Fin p.legs
abbrev J (p : Parameter) := Fin p.itineraries
abbrev T (p : Parameter) := Fin p.decisions
abbrev K (p : Parameter) := Fin p.knownPeriods
abbrev Request (p : Parameter) := J p → ℝ
abbrev Path (p : Parameter) := K p → Request p
abbrev Action (p : Parameter) := Option (J p)
structure Input (p : Parameter) where
  law : Measure (Path p)
  useSeats : I p → J p → Nat
  capacity : I p → ℝ
structure Rule (p : Parameter) where
  accept : T p → Path p → Action p
private def offer {p : Parameter} (w : Path p) (t : Nat) (j : J p) : ℝ :=
  if ht : t < p.knownPeriods then w ⟨t,ht⟩ j else 0
private def cdf {p : Parameter} (d : Input p) (t : K p) (j : J p) (z : ℝ) :=
  (d.law {w | w t j ≤ z}).toReal
private def regular {p : Parameter} (d : Input p) : Prop :=
  p.decisions ≤ p.knownPeriods ∧ IsProbabilityMeasure d.law ∧ (∀ i, 0 ≤ d.capacity i) ∧
  (∀ j, ∃ group : Nat, ∀ i, d.useSeats i j=0 ∨ d.useSeats i j=group) ∧
  (∀ t : K p, (∀ᵐ w ∂d.law, (∀ j, 0 ≤ w t j) ∧ ∀ i j, 0<w t i → 0<w t j → i=j) ∧
    ∀ j, Integrable (fun w => w t j) d.law ∧ ContinuousOn (cdf d t j) (Set.Ioi 0)) ∧
  ∀ h : K p → Set (Request p), (∀ t, MeasurableSet (h t)) →
    d.law {w | ∀ t, w t ∈ h t} = ∏ t, d.law {w | w t ∈ h t}
private def concrete {p : Parameter} (d : Input p) : Prop :=
  0<p.knownPeriods ∧ (∀ i, ∃ n : Nat, d.capacity i=(n : ℝ)) ∧
  ∀ t : K p, ∀ j : J p, ∃ b : ℝ, 0<b ∧ ∀ z : ℝ, 0≤z →
    cdf d t j z = cdf d t j 0 + (1-cdf d t j 0)*min 1 (z/b)
-- A true conditional distribution and the printed ratio can be imposed
-- simultaneously only on a restricted set of laws. No division by zero.
private def literal {p : Parameter} (d : Input p) : Prop :=
  ∀ t j, 0 < 1-cdf d t j 0 → ∀ z : ℝ, 0 ≤ z →
     (d.law {w | 0<w t j ∧ w t j≤z}).toReal / (1-cdf d t j 0) =
     cdf d t j z / (1-cdf d t j 0)
private def seen {p : Parameter} (info : Information) (t : T p) (w : Path p) : Path p :=
  let upper := match info with | .startingHorizon => p.decisions | .printedHorizon => p.knownPeriods
  fun k j => if t.val ≤ k.val ∧ k.val < upper then w k j else 0

theorem extraFareVisibleOnlyWithPrintedHorizon {p : Parameter} (t : T p) (k : K p)
    (j : J p) (w : Path p) (extra : p.decisions ≤ k.val) (positive : w k j ≠ 0) :
    seen .startingHorizon t w k j = 0 ∧ seen .printedHorizon t w k j ≠ 0 := by
  have past : t.val ≤ k.val := Nat.le_trans (Nat.le_of_lt t.isLt) extra
  simp [seen, Nat.not_lt.mpr extra, k.isLt, past, positive]
private def seat {p : Parameter} (d : Input p) (i : I p) : Action p → Nat
  | none => 0
  | some j => d.useSeats i j
private def rules {p : Parameter} (info : Information) (d : Input p) (a : Rule p) : Prop :=
  (∀ t, @Measurable _ _ (MeasurableSpace.comap (seen info t) inferInstance) ⊤ (a.accept t)) ∧
  ∀ᵐ w ∂d.law, ∀ i, (∑ t : T p, ((seat d i (a.accept t w)) : ℝ)) ≤ d.capacity i ∧
    ∀ t : T p, (seat d i (a.accept t w) : ℝ) ≤ d.capacity i -
       ∑ u : T p, if t.val < u.val then (seat d i (a.accept u w) : ℝ) else 0
def model (info : Information) (definition : ConditionalLaw) (scope : DataScope) (p : Parameter) :
    ModelJudge.Model (Input p) (Rule p) ℝ where
  Raw := fun _ => Rule p
  accepts := fun d => regular d ∧ (match scope with | .paper => True | .uniformDescription => concrete d) ∧
    (match definition with | .probabilityLaw => True | .literalOnDefinedArguments => literal d)
  feasible := rules info
  observe := fun _ a => a
  value := fun d a => ∫ w, ∑ t : T p, match a.accept t w with
    | none => 0
    | some j => offer w t.val j
    ∂d.law
  sense := .max
end
end AdaptedBookingScopes
