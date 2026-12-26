import SignedIntegral
import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory
structure Parameter where
  horizon : Nat
  info : Fin (horizon+1) → Nat
  decision : Fin (horizon+1) → Nat
  integers : Fin (horizon+1) → Nat
  states : Fin (horizon+1) → Nat
  rows : Fin (horizon+1) → Nat
abbrev T (p : Parameter) := Fin (p.horizon+1)
abbrev D (p : Parameter) (t : T p) := Fin (p.decision t) → ℝ
abbrev Path (p : Parameter) := (t : T p) → Fin (p.info t) → ℝ
def past {p : Parameter} (t : T p) (ω : Path p) : Path p :=
  fun s i => if s ≤ t then ω s i else 0
structure Input (p : Parameter) where
  law : Measure (Path p)
  support : Set (Path p)
  cost : (t : T p) → Path p → Fin (p.decision t) → ℝ
  rhs : (t : T p) → Path p → Fin (p.states t) → ℝ
  minimum : (t : T p) → Path p → Fin (p.rows t) → ℝ
  stateMatrix : (t : T p) → Path p → Fin (p.states t) → Fin (p.decision t) → ℝ
  previousMatrix : (t s : T p) → Path p → Fin (p.states t) → Fin (p.decision s) → ℝ
  resourceMatrix : (t : T p) → Path p → Fin (p.rows t) → Fin (p.decision t) → ℝ
structure Plan (p : Parameter) where
  action : (t : T p) → Path p → D p t
abbrev Value (_ : Parameter) := EReal
def localSet {p : Parameter} (d : Input p) (t : T p) (ω : Path p) : Set (D p t) :=
  {v | (∀ i : Fin (p.decision t), i.val < p.integers t → ∃ z : Int, v i = (z : ℝ)) ∧
    ∀ r : Fin (p.rows t), d.minimum t (past t ω) r ≤ ∑ i, d.resourceMatrix t (past t ω) r i * v i}
def stage {p : Parameter} (d : Input p) (ω : Path p) (y : (s : T p) → D p s)
    (t : T p) (current : D p t) : Prop :=
  current ∈ localSet d t ω ∧ ∀ r,
    (∑ i, d.stateMatrix t (past t ω) r i * current i) +
    (∑ s : T p, if s.val+1 = t.val then (∑ i, d.previousMatrix t s (past t ω) r i * y s i) else 0) =
      d.rhs t (past t ω) r
def policy {p : Parameter} (x : Plan p) : Prop :=
  ∀ t, (∀ ω, x.action t ω = x.action t (past t ω)) ∧
    (∀ i, Measurable (fun ω : Path p => x.action t (past t ω) i))
def feasiblePolicy {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  policy x ∧ ∀ᵐ ω ∂d.law, ∀ t, stage d ω (fun s => x.action s (past s ω)) t (x.action t (past t ω))
def total {p : Parameter} (d : Input p) (x : Plan p) (ω : Path p) : ℝ :=
  ∑ t, ∑ i, d.cost t (past t ω) i * x.action t (past t ω) i
def measurableData {p : Parameter} (d : Input p) : Prop :=
  ∀ t, (∀ i, Measurable (fun ω => d.cost t (past t ω) i)) ∧
    (∀ r, Measurable (fun ω => d.rhs t (past t ω) r) ∧
      ∀ i, Measurable (fun ω => d.stateMatrix t (past t ω) r i)) ∧
    (∀ s : T p, s.val+1 = t.val → ∀ r i, Measurable (fun ω => d.previousMatrix t s (past t ω) r i)) ∧
    (∀ r, Measurable (fun ω => d.minimum t (past t ω) r) ∧
      ∀ i, Measurable (fun ω => d.resourceMatrix t (past t ω) r i))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => IsProbabilityMeasure d.law ∧ p.info 0 = 1 ∧
    (∀ t, p.integers t ≤ p.decision t) ∧ measurableData d ∧
    (∀ ω, ω ∈ d.support ↔ ∀ U : Set (Path p), IsOpen U → ω ∈ U → d.law U ≠ 0) ∧
    (∀ ω ∈ d.support, ∀ i, ω 0 i = 1) ∧
    (∀ t, (∀ᵐ ω ∂d.law, IsCompact (localSet d t ω)) ∧ Integrable (fun ω => Metric.diam (localSet d t ω)) d.law) ∧
    (∀ ω ∈ d.support, ∀ t (y : (s : T p) → D p s),
      (∀ s, s < t → stage d ω y s (y s)) → ∃ v, stage d ω y t v)
  feasible := fun d x => feasiblePolicy d x ∧ SignedIntegral.defined d.law (total d x)
  observe := fun _ x => x
  value := fun d x => SignedIntegral.integral d.law (total d x)
  sense := .min
end
end WholeReference
