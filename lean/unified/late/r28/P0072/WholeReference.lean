import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  customers : Nat
  trucks : Nat
  drones : Nat
abbrev I (p : Parameter) := Fin p.customers
abbrev V (p : Parameter) := Option (I p)
abbrev K (p : Parameter) := Fin p.trucks
abbrev D (p : Parameter) := Fin p.drones
structure Input (p : Parameter) where
  arc : V p → V p → Bool
  eligible : I p → Bool
  energyOK : I p → I p → Bool
  truckTime : V p → V p → ℝ
  flightTime : I p → I p → ℝ
  truckService : I p → ℝ
  droneService : I p → ℝ
  prep : ℝ
  demand : I p → ℝ
  droneWeight : ℝ
  truckCap : ℝ
  mountCap : Nat
  deadline : V p → ℝ
  mCount : ℝ
  mFanout : ℝ
  mLoad : I p → ℝ
  mDepart : I p → ℝ
  mDrive : I p → V p → ℝ
  mFlight : I p → I p → ℝ
  mSequence : I p → I p → I p → ℝ
  mReturn : I p → I p → ℝ
structure Plan (p : Parameter) where
  drive : K p → V p → V p → Bool
  mounted : K p → D p → Bool
  launch : K p → I p → Bool
  delivery : I p → I p → Bool
  sequence : I p → I p → Bool
  allocated : K p → I p → ℝ
  time : V p → ℝ
  dwell : I p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def trucksUsing {p : Parameter} (x : Plan p) (i j : V p) := ∑ k, bit (x.drive k i j)
private def mountedCount {p : Parameter} (x : Plan p) (k : K p) := ∑ d, bit (x.mounted k d)
private def launchCount {p : Parameter} (x : Plan p) (i : I p) := ∑ k, bit (x.launch k i)
private def arrivals {p : Parameter} (x : Plan p) (k : K p) (i : V p) := ∑ j, bit (x.drive k j i)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, d.arc i i = false
  feasible := fun d x =>
    (∀ k i j, x.drive k i j = true → d.arc i j = true) ∧
    (∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false) ∧
    (∀ j : I p, (∑ k, arrivals x k (some j)) + (∑ i, bit (x.delivery i j)) = 1) ∧
    (∀ k, (∑ j : I p, bit (x.drive k none (some j))) ≤ 1 ∧ mountedCount x k ≤ (d.mountCap : ℝ)) ∧
    (∀ k (j : V p), arrivals x k j = ∑ i, bit (x.drive k j i)) ∧
    (∀ i j, d.eligible j = true → bit (x.delivery i j) ≤ launchCount x i ∧
      bit (x.delivery i j) ≤ bit (d.energyOK i j)) ∧
    (∀ k i, bit (x.launch k i) ≤ mountedCount x k ∧ bit (x.launch k i) ≤ arrivals x k (some i)) ∧
    (∀ j, d.eligible j = true → (∑ i, bit (x.delivery i j)) = ∑ i, bit (x.sequence i j)) ∧
    (∀ i j, d.eligible j = true →
      (d.eligible i = true → bit (x.sequence i j) + launchCount x i ≤ 1 + bit (x.delivery i j) ∧
        (∀ l, bit (x.delivery l i) - bit (x.delivery l j) ≤ 1 + launchCount x i - bit (x.sequence i j)) ∧
        bit (x.sequence i j) ≤ (∑ l, bit (x.delivery l i)) + launchCount x i) ∧
      (d.eligible i = false → bit (x.sequence i j) ≤ bit (x.delivery i j))) ∧
    (∀ i k, (∑ j, bit (x.sequence i j)) ≤ mountedCount x k + d.mCount * (1 - bit (x.launch k i))) ∧
    (∀ i, (∑ j, bit (x.sequence i j)) ≤ 1 + d.mFanout * launchCount x i) ∧
    (∀ j k, 0 ≤ x.allocated k j ∧ d.demand j + (∑ i, d.demand i * bit (x.delivery j i)) -
      x.allocated k j ≤ d.mLoad j * (1 - arrivals x k (some j))) ∧
    (∀ k, (∑ j, x.allocated k j) + d.droneWeight * mountedCount x k ≤ d.truckCap) ∧
    (∀ j : I p, d.truckTime none (some j) - x.time (some j) ≤ d.mDepart j * (1 - trucksUsing x none (some j))) ∧
    (∀ i j, x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - trucksUsing x (some i) j)) ∧
    (∀ i j, d.eligible j = true → x.time (some i) + d.prep + d.flightTime i j - x.time (some j) ≤
      d.mFlight i j * (2 - bit (x.sequence i j) - bit (x.delivery i j)) ∧
      x.time (some j) + d.droneService j + d.flightTime j i - x.time (some i) - x.dwell i ≤
      d.mReturn i j * (1 - bit (x.delivery i j))) ∧
    (∀ l i j, d.eligible i = true → d.eligible j = true →
      x.time (some i) + d.droneService i + d.flightTime i l + d.prep + d.flightTime l j - x.time (some j) ≤
      d.mSequence i j l * (2 - bit (x.sequence i j) - bit (x.delivery l i))) ∧
    (∀ i, 0 ≤ x.dwell i ∧ d.truckService i * (∑ k, arrivals x k (some i)) ≤ x.dwell i) ∧
    (∀ i, 0 ≤ x.time i ∧ x.time i ≤ d.deadline i) ∧ (∀ id, (∑ k, bit (x.mounted k id)) ≤ 1)
  observe := fun _ x => x
  value := fun d x => (∑ i, ∑ j, d.truckTime i j * trucksUsing x i j) + (∑ i, x.dwell i)
  sense := .min
end
end WholeReference
