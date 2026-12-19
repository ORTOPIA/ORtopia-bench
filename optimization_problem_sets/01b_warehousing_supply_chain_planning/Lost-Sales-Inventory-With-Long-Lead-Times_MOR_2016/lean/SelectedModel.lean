import ModelJudge
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Integral.Bochner

namespace PipelineInitializationScopes
open MeasureTheory
open scoped ENNReal Classical
noncomputable section
/- The printed time-zero zeros do not prescribe a first operating state.
These alternatives either start day one empty or supply its state explicitly.
Amounts are continuous; finite third demand moment does not bound the costs
of arbitrary randomized orders, so the objective takes values in [0,+∞]. -/
inductive Initialization | emptyDayOne | suppliedDayOne
inductive Orders | nonnegative | signed
structure Parameter where
  horizon : Nat
  lead : Nat
abbrev Pipe (p : Parameter) := Fin p.lead → ℝ
abbrev State (p : Parameter) := ℝ × Pipe p
structure Input (p : Parameter) where
  holding : ℝ
  lost : ℝ
  demand : Measure ℝ
  first : State p
structure Policy (p : Parameter) where
  -- A measurable probability kernel allows independent randomization at
  -- each decision given precisely the calendar time and current state.
  orders : Fin p.horizon → State p → Measure ℝ
private def admissible {p : Parameter} (a : Orders) (u : Policy p) : Prop :=
  ∀ t, (∀ A : Set ℝ, MeasurableSet A → Measurable (fun s => u.orders t s A)) ∧
    ∀ s, IsProbabilityMeasure (u.orders t s) ∧ (match a with
      | .signed => True
      | .nonnegative => ∀ᵐ q ∂(u.orders t s), 0≤q)
private def first {p : Parameter} (b : Initialization) (d : Input p) : State p :=
  match b with | .emptyDayOne => (0,fun _ => 0) | .suppliedDayOne => d.first
private def net {p : Parameter} (s : State p) (z : ℝ) := s.1+(if h : 0<p.lead then s.2 ⟨0,h⟩ else 0)-z
private def next {p : Parameter} (s : State p) (q z : ℝ) : State p :=
  (max (net s z) 0, fun i => if h : i.val+1<p.lead then s.2 ⟨i.val+1,h⟩ else q)
private def periodCost {p : Parameter} (d : Input p) (s : State p) (t : Nat) (z : ℝ) : ℝ≥0∞ :=
  if t<p.lead then 0 else ENNReal.ofReal (d.holding*max (net s z) 0+d.lost*max (-net s z) 0)
private def expected {p : Parameter} (d : Input p) (u : Policy p) : Nat → Nat → State p → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, t, s =>
    let afterOrder := fun q : ℝ => ∫⁻ z, periodCost d s t z + expected d u n (t+1) (next s q z) ∂d.demand
    if h : t<p.horizon then ∫⁻ q, afterOrder q ∂(u.orders ⟨t,h⟩ s) else afterOrder 0
def model (b : Initialization) (a : Orders) (p : Parameter) : ModelJudge.Model (Input p) (Policy p) ℝ≥0∞ where
  Raw := fun _ => Policy p
  accepts := fun d => 0<p.lead ∧ p.lead<p.horizon ∧ 0<d.holding ∧ 0<d.lost ∧
    IsProbabilityMeasure d.demand ∧ (∀ᵐ z ∂d.demand, 0≤z) ∧
    Integrable (fun z : ℝ => z^3) d.demand ∧ (∀ z : ℝ, d.demand {z} ≠ 1) ∧
    (match b with | .emptyDayOne => True | .suppliedDayOne => 0≤d.first.1 ∧ ∀ i, 0≤d.first.2 i)
  feasible := fun _ u => admissible a u
  observe := fun _ u => u
  value := fun d u => expected d u (p.horizon+p.lead) 0 (first b d)
  sense := .min
end
end PipelineInitializationScopes
