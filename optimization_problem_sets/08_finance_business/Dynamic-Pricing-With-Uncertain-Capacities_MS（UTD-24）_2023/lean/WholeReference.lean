import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace WholeReference
open MeasureTheory Set
open scoped ENNReal
noncomputable section
abbrev Parameter := Unit
abbrev Input (_ : Parameter) := ℝ  -- prior probability α of the one-unit capacity type
abbrev Firm := Bool
abbrev Short := Bool
abbrev Winner := Option Firm
structure Strategies where
  first : Firm → Short → Measure ℝ
  /-- Own and rival prices, then the observed (possibly absent) initial seller. -/
  second : Firm → ℝ → ℝ → Winner → Measure ℝ
  posterior : Firm → ℝ → ℝ
abbrev Plan (_ : Parameter) := Strategies
abbrev Value (_ : Parameter) := Firm → Short → ℝ

def sale (own rival : ℝ) : ℝ :=
  if own>1 then 0 else if own<rival then 1 else if own=rival then 1/2 else 0
def monopoly (own : ℝ) : ℝ := if own≤1 then own else 0
def supportHistory (i : Firm) (p q : ℝ) (w : Winner) : Prop :=
  match w with
  | none => p>1 ∧ q>1
  | some j => if j=i then 0<sale p q else 0<sale q p
def returnAt (s : Strategies) (i : Firm) (p q : ℝ) (w : Winner) (rivalActive v : ℝ) : ℝ :=
  rivalActive*(∫ z, v*sale v z ∂s.second (!i) q p w) + (1-rivalActive)*monopoly v
def secondValue (s : Strategies) (i : Firm) (p q : ℝ) (w : Winner) (active : ℝ) : ℝ :=
  ∫ v, returnAt s i p q w active v ∂s.second i p q w
def competition (s : Strategies) (i : Firm) (q : ℝ) (w : Winner) : ℝ :=
  if w=some (!i) then 1-s.posterior i q else 1
def afterSale (s : Strategies) (i : Firm) (own rival : Short) (p q : ℝ) (w : Winner) : ℝ :=
  if own && decide (w=some i) then 0 else
    secondValue s i p q w (if rival && decide (w=some (!i)) then 0 else 1)
def twoPeriods (s : Strategies) (i : Firm) (own rival : Short) (p q : ℝ) : ℝ :=
  let myWin := sale p q
  let otherWin := sale q p
  myWin*(p+afterSale s i own rival p q (some i)) +
    otherWin*afterSale s i own rival p q (some (!i)) +
    (1-myWin-otherWin)*afterSale s i own rival p q none
def firstReturn (a : ℝ) (s : Strategies) (i : Firm) (c : Short) (p : ℝ) : ℝ :=
  a*(∫ q, twoPeriods s i c true p q ∂s.first (!i) true) +
    (1-a)*(∫ q, twoPeriods s i c false p q ∂s.first (!i) false)
def interim (a : ℝ) (s : Strategies) (i : Firm) (c : Short) : ℝ :=
  ∫ p, firstReturn a s i c p ∂s.first i c

-- This identity for all measurable price sets gives Bayes at atoms and the
-- posterior almost everywhere for continuous or mixed first-round laws.
def consistent (a : ℝ) (s : Strategies) : Prop :=
  ∀ i, Measurable (s.posterior i) ∧ (∀ p, 0≤s.posterior i p ∧ s.posterior i p≤1) ∧
    ∀ A : Set ℝ, MeasurableSet A →
      a*(∫ q in A, s.posterior i q ∂s.first (!i) true) +
      (1-a)*(∫ q in A, s.posterior i q ∂s.first (!i) false) =
      a*((s.first (!i) true A).toReal)
def probabilityStrategies (s : Strategies) : Prop :=
  (∀ i c, s.first i c univ=1) ∧
  (∀ i p q w, s.second i p q w univ=1) ∧
  ∀ i w (A : Set ℝ), MeasurableSet A → Measurable (fun z : ℝ × ℝ => s.second i z.1 z.2 w A)
def continuationOptimal (s : Strategies) : Prop :=
  ∀ i p q w, supportHistory i p q w →
    let a := competition s i q w
    Integrable (returnAt s i p q w a) (s.second i p q w) ∧
    ∀ v, returnAt s i p q w a v ≤ secondValue s i p q w a
def initialOptimal (a : ℝ) (s : Strategies) : Prop :=
  ∀ i c, Integrable (firstReturn a s i c) (s.first i c) ∧
    ∀ p, (∀ t, Integrable (twoPeriods s i c t p) (s.first (!i) t)) ∧
      firstReturn a s i c p ≤ interim a s i c
def model (_ : Parameter) : ModelJudge.Model ℝ Strategies (Firm → Short → ℝ) where
  Raw := fun _ => Strategies
  accepts := fun a => 0≤a ∧ a≤1
  feasible := fun a s => probabilityStrategies s ∧ consistent a s ∧ continuationOptimal s ∧
    (∀ i p q w b, supportHistory i p q w → (b=0 ∨ b=1) →
       Integrable (returnAt s i p q w b) (s.second i p q w)) ∧ initialOptimal a s
  observe := fun _ x => x
  value := interim
  sense := .max
end
end WholeReference
