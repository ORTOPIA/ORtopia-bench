import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  stations : Nat
  scenarios : Nat
abbrev J (p : Parameter) := Fin p.stations
abbrev N (p : Parameter) := Fin (p.stations+1)
abbrev S (p : Parameter) := Fin p.scenarios
abbrev Arc (p : Parameter) := {a : N p × N p // a.1 ≠ a.2}
structure Input (p : Parameter) where
  distanceCost : Arc p → ℝ
  capacity : ℝ
  docks : J p → Nat
  current : J p → Nat
  tolerance : ℝ
  penalty : ℝ
  probability : S p → ℝ
  netOut : S p → J p → ℝ
structure Plan (p : Parameter) where
  selected : Arc p → Bool
  loadOn : S p → Arc p → ℝ
  increase : S p → J p → ℝ
  decrease : S p → J p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def ceilInteger (r : ℝ) : Int :=
  Classical.epsilon (fun z : Int => (z : ℝ) - 1 < r ∧ r ≤ z)
private def minCost {p : Parameter} (d : Input p) : ℝ :=
  Classical.epsilon (fun v : ℝ => (∃ a, d.distanceCost a = v) ∧ ∀ a, v ≤ d.distanceCost a)
private def arcSum {p : Parameter} (select : Arc p → Prop) (cost : Arc p → ℝ) : ℝ := by
  classical
  exact ∑ a, if select a then cost a else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.stations ∧ (∀ j, d.current j ≤ d.docks j) ∧ 0 ≤ d.capacity ∧
    0 ≤ d.tolerance ∧ 0 < d.penalty ∧ (∀ s, 0 ≤ d.probability s) ∧ (∑ s, d.probability s) = 1
  feasible := fun d x =>
    (∀ j : J p, arcSum (fun a => a.val.2 = j.succ) (fun a => bit (x.selected a)) = 1 ∧
      arcSum (fun a => a.val.1 = j.succ) (fun a => bit (x.selected a)) = 1) ∧
    (∀ group : Finset (N p), 0 ∉ group → 2 < group.card →
      arcSum (fun a => a.val.1 ∈ group ∧ a.val.2 ∈ group) (fun a => bit (x.selected a)) ≤
        (group.card : ℝ) - 1) ∧
    (∀ a : Arc p, a.val.1 ≠ 0 → a.val.2 ≠ 0 →
      bit (x.selected a) + bit (x.selected ⟨(a.val.2, a.val.1), Ne.symm a.property⟩) ≤ 1) ∧
    (∀ s a, 0 ≤ x.loadOn s a ∧ x.loadOn s a ≤ d.capacity * bit (x.selected a)) ∧
    (∀ s (j : J p),
      let slack : ℝ := (ceilInteger (d.tolerance * d.docks j) : ℝ)
      arcSum (fun a => a.val.1 = j.succ) (x.loadOn s) - arcSum (fun a => a.val.2 = j.succ) (x.loadOn s) =
        d.netOut s j + x.increase s j - x.decrease s j ∧
      0 ≤ x.increase s j ∧ x.increase s j ≤ min slack (d.current j : ℝ) ∧
      0 ≤ x.decrease s j ∧ x.decrease s j ≤ min slack ((d.docks j : ℝ) - d.current j))
  observe := fun _ x => x
  value := fun d x => (∑ a, d.distanceCost a * bit (x.selected a)) + d.penalty * minCost d *
    (∑ s, d.probability s * ∑ j, (x.increase s j + x.decrease s j))
  sense := .min
end
end WholeReference
