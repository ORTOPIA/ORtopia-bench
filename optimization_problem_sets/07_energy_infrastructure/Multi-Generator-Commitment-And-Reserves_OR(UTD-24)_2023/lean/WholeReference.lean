import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0069, mathematical_model.tex (1a) and its full constraint block.
Period t in Fin T is paper period t.val+1. The startup fee is an epigraph
variable: any feasible reported fee, not just its best feasible value, contributes
to the objective. Simultaneous on/off events are not separately forbidden. -/
namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  units : Nat
  periods : Nat
abbrev UnitId (p : Parameter) := Fin p.units
abbrev Period (p : Parameter) := Fin p.periods
structure Input (p : Parameter) where
  initiallyOn : UnitId p → Bool
  initialPower : UnitId p → ℝ
  fixedCost : UnitId p → ℝ
  generationCost : UnitId p → ℝ
  startupCost : UnitId p → Nat → ℝ
  minUp : UnitId p → Nat
  minDown : UnitId p → Nat
  rampUp : UnitId p → ℝ
  rampDown : UnitId p → ℝ
  startupRamp : UnitId p → ℝ
  shutdownRamp : UnitId p → ℝ
  minPower : UnitId p → ℝ
  maxPower : UnitId p → ℝ
  load : Period p → ℝ
  reserve : Period p → ℝ

structure Plan (p : Parameter) where
  committed : UnitId p → Period p → Bool
  startup : UnitId p → Period p → Bool
  shutdown : UnitId p → Period p → Bool
  generated : UnitId p → Period p → ℝ
  available : UnitId p → Period p → ℝ

structure Decision (p : Parameter) extends Plan p where
  fee : UnitId p → Period p → ℝ

private def bit (b : Bool) : ℝ := if b then 1 else 0
abbrev Value (_ : Parameter) := ℝ

private def before {p : Parameter} {α : Type} (initial : α) (f : Period p → α)
    (t : Period p) : α :=
  match h : t.val with
  | 0 => initial
  | n+1 => f ⟨n, by have := t.isLt; omega⟩

noncomputable def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ i t,
    let prevOn := bit (before (d.initiallyOn i) (x.committed i) t)
    let prevPower := before (d.initialPower i) (x.generated i) t
    (∀ k : Nat, 1 ≤ k → k ≤ t.val →
      d.startupCost i k * (bit (x.committed i t) -
        ∑ h : Period p, if h.val < t.val ∧ t.val ≤ h.val+k then bit (x.committed i h) else 0)
      ≤ x.fee i t) ∧
    bit (x.startup i t) - bit (x.shutdown i t) = bit (x.committed i t) - prevOn ∧
    (d.minUp i ≤ t.val+1 →
      (∑ h : Period p, if h.val ≤ t.val ∧ t.val < h.val+d.minUp i then bit (x.startup i h) else 0)
      ≤ bit (x.committed i t)) ∧
    (d.minDown i ≤ t.val+1 →
      (∑ h : Period p, if h.val ≤ t.val ∧ t.val < h.val+d.minDown i then bit (x.shutdown i h) else 0)
      ≤ 1 - bit (x.committed i t)) ∧
    x.generated i t - prevPower ≤ d.rampUp i * prevOn + d.startupRamp i * bit (x.startup i t) ∧
    prevPower - x.generated i t ≤ d.rampDown i * bit (x.committed i t) + d.shutdownRamp i * bit (x.shutdown i t) ∧
    d.minPower i * bit (x.committed i t) ≤ x.generated i t ∧ x.generated i t ≤ x.available i t ∧
    x.available i t ≤ d.maxPower i * bit (x.committed i t) ∧
    0 ≤ x.fee i t ∧ 0 ≤ x.generated i t ∧ 0 ≤ x.available i t) ∧
  ∀ t, d.load t ≤ ∑ i, x.generated i t ∧ d.load t + d.reserve t ≤ ∑ i, x.available i t

noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun _ => True -- structural domains in Input; (1) gives feasibility conditions
  feasible := feasible
  observe := fun _ x => x.toPlan
  value := fun d x => ∑ i, ∑ t, (d.fixedCost i * bit (x.committed i t) +
    d.generationCost i * x.generated i t + x.fee i t)
  sense := .min

end WholeReference
