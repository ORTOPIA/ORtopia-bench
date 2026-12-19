import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  surgeries : Nat
  doctors : Nat
  rooms : Nat
  samples : Nat
abbrev I (p : Parameter) := Fin p.surgeries
abbrev A (p : Parameter) := Fin p.doctors
abbrev R (p : Parameter) := Fin p.rooms
abbrev S (p : Parameter) := Fin p.samples
structure Input (p : Parameter) where
  doctorEligible : I p → A p → Bool
  roomEligible : I p → R p → Bool
  regular : A p → Bool
  callable : A p → Bool
  shiftStart : A p → ℝ
  shiftEnd : A p → ℝ
  endTime : ℝ
  mStart : ℝ
  mSeq : ℝ
  mDoctor : ℝ
  mRoom : ℝ
  duration : S p → I p → ℝ
  openFee : R p → ℝ
  summonFee : A p → ℝ
  idleDoctorRate : A p → ℝ
  overtimeDoctorRate : A p → ℝ
  idleRoomRate : R p → ℝ
  overtimeRoomRate : R p → ℝ
  waitRate : I p → ℝ
  confidence : ℝ
structure Plan (p : Parameter) where
  doctor : I p → A p → Bool
  room : I p → R p → Bool
  opened : R p → Bool
  summoned : A p → Bool
  planned : I p → ℝ
  before : I p → I p → Bool
  doctorOrder : I p → I p → A p → Bool
  roomOrder : I p → I p → R p → Bool
  threshold : ℝ
  excess : S p → ℝ
  actual : S p → I p → ℝ
  wait : S p → I p → ℝ
  overtimeDoctor : S p → A p → ℝ
  overtimeRoom : S p → R p → ℝ
  idleDoctor : S p → A p → ℝ
  idleRoom : S p → R p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def sequenceRow (ab ba selectedA selectedB global : Bool) : Prop :=
  let both := bit ab + bit ba
  bit ab ≤ bit global ∧ both ≤ bit selectedA ∧ both ≤ bit selectedB ∧
    bit selectedA + bit selectedB - 1 ≤ both
private def loss {p : Parameter} (d : Input p) (x : Plan p) (s : S p) : ℝ :=
  (∑ a, (d.idleDoctorRate a * x.idleDoctor s a + d.overtimeDoctorRate a * x.overtimeDoctor s a)) +
  (∑ r, (d.idleRoomRate r * x.idleRoom s r + d.overtimeRoomRate r * x.overtimeRoom s r)) +
  ∑ i, d.waitRate i * x.wait s i

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.samples ∧ 0 ≤ d.confidence ∧ d.confidence < 1 ∧ (∀ s i, 0 ≤ d.duration s i)
  feasible := fun d x =>
    (∀ i, (∑ a, bit (x.doctor i a)) = 1 ∧ (∑ r, bit (x.room i r)) = 1 ∧
      0 ≤ x.planned i ∧ x.planned i ≤ d.endTime ∧ x.before i i = false) ∧
    (∀ i r, bit (x.room i r) ≤ bit (d.roomEligible i r) ∧ bit (x.room i r) ≤ bit (x.opened r)) ∧
    (∀ i a, bit (x.doctor i a) ≤ bit (d.doctorEligible i a) ∧
      bit (x.doctor i a) ≤ bit (d.regular a) + bit (x.summoned a) ∧
      (d.doctorEligible i a = true → d.shiftStart a - d.mStart*(1-bit (x.doctor i a)) ≤ x.planned i)) ∧
    (∀ a, bit (x.summoned a) ≤ bit (d.callable a)) ∧
    (∀ i j, i ≠ j → bit (x.before i j) + bit (x.before j i) ≤ 1) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → bit (x.before i j) + bit (x.before j k) - 1 ≤ bit (x.before i k)) ∧
    (∀ i j a, sequenceRow (x.doctorOrder i j a) (x.doctorOrder j i a) (x.doctor i a) (x.doctor j a) (x.before i j)
      ∨ (i = j ∧ x.doctorOrder i j a = false)) ∧
    (∀ i j r, sequenceRow (x.roomOrder i j r) (x.roomOrder j i r) (x.room i r) (x.room j r) (x.before i j)
      ∨ (i = j ∧ x.roomOrder i j r = false)) ∧
    (∀ i j a r, i ≠ j → d.doctorEligible i a = true → d.doctorEligible j a = true →
      d.roomEligible i r = true → d.roomEligible j r = true →
      bit (x.doctor i a) + bit (x.doctor j a) + bit (x.roomOrder i j r) - 2 ≤ bit (x.doctorOrder i j a) ∧
      bit (x.room i r) + bit (x.room j r) + bit (x.doctorOrder i j a) - 2 ≤ bit (x.roomOrder i j r)) ∧
    (∀ s, 0 ≤ x.excess s ∧ loss d x s - x.threshold ≤ x.excess s) ∧
    (∀ s i j, i ≠ j → x.actual s i + d.duration s i - d.mSeq*(1-bit (x.before i j)) ≤ x.actual s j) ∧
    (∀ s i, 0 ≤ x.actual s i ∧ x.planned i ≤ x.actual s i ∧ 0 ≤ x.wait s i ∧
      x.actual s i - x.planned i ≤ x.wait s i) ∧
    (∀ s i a, d.doctorEligible i a = true → x.actual s i + d.duration s i - d.shiftEnd a -
      d.mDoctor*(1-bit (x.doctor i a)+bit (x.summoned a)) ≤ x.overtimeDoctor s a) ∧
    (∀ s i r, d.roomEligible i r = true → x.actual s i + d.duration s i - d.endTime -
      d.mRoom*(1-bit (x.room i r)) ≤ x.overtimeRoom s r) ∧
    (∀ s a, 0 ≤ x.overtimeDoctor s a ∧ 0 ≤ x.idleDoctor s a ∧
      (d.shiftEnd a - d.shiftStart a - (∑ i, d.duration s i * bit (x.doctor i a))) *
      bit (d.regular a) + x.overtimeDoctor s a ≤ x.idleDoctor s a) ∧
    (∀ s r, 0 ≤ x.overtimeRoom s r ∧ 0 ≤ x.idleRoom s r ∧
      d.endTime * bit (x.opened r) - (∑ i, d.duration s i * bit (x.room i r)) + x.overtimeRoom s r ≤ x.idleRoom s r)
  observe := fun _ x => x
  value := fun d x => (∑ r, d.openFee r * bit (x.opened r)) + (∑ a, d.summonFee a * bit (x.summoned a)) +
    x.threshold + (∑ s, x.excess s) / ((p.samples : ℝ) * (1 - d.confidence))
  sense := .min
end
end WholeReference
