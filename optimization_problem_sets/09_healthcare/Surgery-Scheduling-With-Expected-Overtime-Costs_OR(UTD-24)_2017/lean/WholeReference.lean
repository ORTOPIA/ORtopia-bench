import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  surgeries : Nat
  staff : Nat
  rooms : Nat
  extraSamples : Nat

abbrev Op (p : Parameter) := Fin p.surgeries
abbrev Staff (p : Parameter) := Fin p.staff
abbrev Room (p : Parameter) := Fin p.rooms
abbrev Sample (p : Parameter) := Fin (p.extraSamples+1)
structure Input (p : Parameter) where
  duration : Sample p → Op p → ℝ
  roomOpenCost : Room p → ℝ
  callCost : Staff p → ℝ
  staffOvertimeCost : Staff p → ℝ
  roomOvertimeCost : Room p → ℝ
  regular : Staff p → Bool
  onCall : Staff p → Bool
  staffEligible : Op p → Staff p → Bool
  roomEligible : Op p → Room p → Bool
  shiftStart : Staff p → ℝ
  shiftEnd : Staff p → ℝ
  roomEnd : ℝ
  assignmentM : ℝ
  sequenceM : ℝ
  staffM : ℝ
  roomM : ℝ

structure Plan (p : Parameter) where
  assignedStaff : Op p → Staff p
  assignedRoom : Op p → Room p
  call : Staff p → Bool
  openRoom : Room p → Bool
  precedes : Op p → Op p → Bool
  scheduled : Op p → ℝ
  actual : Sample p → Op p → ℝ
  roomOvertime : Sample p → Room p → ℝ
  staffOvertime : Sample p → Staff p → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

-- For a shared resource the two sequence flags sum to one, each flag implies
-- global precedence, and opposite global directions cannot coexist. The
-- resource-specific flags therefore equal shared assignment times precedence.
def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i, 0 ≤ x.scheduled i ∧ d.staffEligible i (x.assignedStaff i) = true ∧
    d.roomEligible i (x.assignedRoom i) = true ∧ x.openRoom (x.assignedRoom i) = true ∧
    (d.regular (x.assignedStaff i) = true ∨ x.call (x.assignedStaff i) = true)) ∧
  (∀ a, x.call a = true → d.onCall a = true) ∧
  (∀ i a, d.shiftStart a - d.assignmentM * (if x.assignedStaff i = a then 0 else 1) ≤ x.scheduled i) ∧
  (∀ i, x.precedes i i = false) ∧
  (∀ i j, x.precedes i j = true → x.precedes j i = false) ∧
  (∀ i j h, i ≠ j → i ≠ h → j ≠ h → x.precedes i j = true → x.precedes j h = true → x.precedes i h = true) ∧
  (∀ i j, i ≠ j → (x.assignedStaff i = x.assignedStaff j ∨ x.assignedRoom i = x.assignedRoom j) →
    x.precedes i j = true ∨ x.precedes j i = true) ∧
  (∀ n i j, i ≠ j → x.actual n i + d.duration n i -
    d.sequenceM * (1-bit (x.precedes i j)) ≤ x.actual n j) ∧
  (∀ n i, x.scheduled i ≤ x.actual n i) ∧ (∀ n a, 0 ≤ x.staffOvertime n a) ∧
  (∀ n r, 0 ≤ x.roomOvertime n r) ∧
  (∀ n i a, x.actual n i + d.duration n i - d.shiftEnd a - d.staffM *
    ((if x.assignedStaff i = a then 0 else 1) + bit (x.call a)) ≤ x.staffOvertime n a) ∧
  (∀ n i r, x.actual n i + d.duration n i - d.roomEnd -
    d.roomM * (if x.assignedRoom i = r then 0 else 1) ≤ x.roomOvertime n r)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ n i, 0 ≤ d.duration n i
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ r, d.roomOpenCost r * bit (x.openRoom r)) +
    (∑ a, d.callCost a * bit (x.call a)) +
    (∑ n, ((∑ a, d.staffOvertimeCost a * x.staffOvertime n a) +
      ∑ r, d.roomOvertimeCost r * x.roomOvertime n r)) / (p.extraSamples+1 : ℝ)
  sense := .min

end
end WholeReference
