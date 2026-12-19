import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  patients : Nat
  operatingRooms : Nat
  recoveryRooms : Nat
  slots : Nat
abbrev I (p : Parameter) := Fin p.patients
abbrev S := Fin 2
def rooms (p : Parameter) (s : S) := if s = 0 then p.operatingRooms else p.recoveryRooms
abbrev R (p : Parameter) (s : S) := Fin (rooms p s)
abbrev T (p : Parameter) := Fin p.slots
structure Input (p : Parameter) where
  duration : I p → S → Nat
  normalEnd : ℝ
  overtimeCost : S → ℝ
  capacityCost : S → ℝ
structure Plan (p : Parameter) where
  start : I p → (s : S) → R p s → T p → Bool
  occupied : I p → (s : S) → R p s → T p → Bool
  closed : (s : S) → R p s → T p → Bool
  stageLoad : S → T p → ℝ
  complete : I p → S → ℝ
  roomEnd : (s : S) → R p s → ℝ
  overtime : (s : S) → R p s → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i s, 0 < d.duration i s
  feasible := fun d x =>
    (∀ i s r t, p.slots < t.val + d.duration i s → x.start i s r t = false) ∧
    (∀ i s, (∑ r, ∑ t, bit (x.start i s r t)) = 1) ∧
    (∀ s r (t : T p), (∑ i, ∑ a : T p, if a.val ≤ t.val ∧ t.val < a.val + d.duration i s
      then bit (x.start i s r a) else 0) ≤ 1) ∧
    (∀ i s r t, t.val + d.duration i s ≤ p.slots →
      (d.duration i s : ℝ) * bit (x.start i s r t) ≤
      ∑ a : T p, if t.val ≤ a.val ∧ a.val < t.val + d.duration i s then bit (x.occupied i s r a) else 0) ∧
    (∀ s t, (∑ i, ∑ r, bit (x.occupied i s r t)) = x.stageLoad s t) ∧
    (∀ s, (∑ t, x.stageLoad s t) = ∑ i, (d.duration i s : ℝ)) ∧
    (∀ i s, (∑ r, ∑ t, ((t.val : ℝ) + d.duration i s) * bit (x.start i s r t)) = x.complete i s) ∧
    (∀ i, x.complete i 0 ≤ (∑ r, ∑ t, (t.val : ℝ) * bit (x.start i 1 r t)) ∧
      x.complete i 1 - (x.complete i 0 + d.duration i 1) ≤ 0) ∧
    (∀ s r t, (t.val : ℝ) + 1 - x.roomEnd s r ≤ (p.slots : ℝ) * bit (x.closed s r t) ∧
      (∑ i, bit (x.occupied i s r t)) ≤ (p.slots : ℝ) * (1 - bit (x.closed s r t))) ∧
    (∀ s r, x.roomEnd s r - d.normalEnd ≤ x.overtime s r ∧ 0 ≤ x.overtime s r ∧ 0 ≤ x.roomEnd s r) ∧
    (∀ s t, 0 ≤ x.stageLoad s t ∧ x.stageLoad s t ≤ (rooms p s : ℝ)) ∧
    (∀ i s, 0 ≤ x.complete i s)
  observe := fun _ x => x
  value := fun d x => (∑ s : S, ∑ r, d.overtimeCost s * x.overtime s r) +
    ∑ s : S, d.capacityCost s * (rooms p s : ℝ)
  sense := .min
end
end WholeReference
