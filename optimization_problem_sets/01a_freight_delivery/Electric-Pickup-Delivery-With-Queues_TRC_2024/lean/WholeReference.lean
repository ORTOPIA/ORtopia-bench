import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  charges : Nat
  vehicles : Nat
abbrev I (p : Parameter) := Fin p.requests
abbrev F (p : Parameter) := Fin p.charges
abbrev K (p : Parameter) := Fin p.vehicles
abbrev Visit (p : Parameter) := Sum (I p × Bool) (F p)
abbrev N (p : Parameter) := Sum Bool (Visit p)
private def depot {p : Parameter} : N p := .inl false
private def finish {p : Parameter} : N p := .inl true
private def isCharge {p : Parameter} : N p → Bool
  | .inr (.inr _) => true
  | _ => false
structure Input (p : Parameter) where
  distance : N p → N p → ℝ
  transit : N p → N p → ℝ
  consumption : N p → N p → ℝ
  service : N p → ℝ
  loadChange : N p → ℝ
  earliest : N p → ℝ
  latest : N p → ℝ
  loadCap : ℝ
  batteryCap : ℝ
  chargeTime : ℝ
  bigM : ℝ
  physicalCustomer : I p × Bool → Nat
  physicalCharger : F p → Nat
  distanceWeight : ℝ
  waitWeight : ℝ
structure Plan (p : Parameter) where
  drives : N p → N p → Bool
  before : N p → N p → Bool
  vehicle : N p → K p → Bool
  load : N p → ℝ
  battery : N p → ℝ
  arrival : N p → ℝ
  start : N p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def outflow {p : Parameter} (x : Plan p) (i : N p) := ∑ j, bit (x.drives i j)
private def inflow {p : Parameter} (x : Plan p) (j : N p) := ∑ i, bit (x.drives i j)
private def chargeDuration {p : Parameter} (d : Input p) (x : Plan p) (i : N p) := (d.batteryCap - x.battery i)*d.chargeTime

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.loadCap ∧ 0 ≤ d.batteryCap ∧ 0 ≤ d.chargeTime ∧ 0 ≤ d.bigM
  feasible := fun d x =>
    (∀ i j, (i = finish ∨ j = depot ∨ i = j) → x.drives i j = false) ∧
    (∀ a : I p × Bool, outflow x (.inr (.inl a)) = 1 ∧ inflow x (.inr (.inl a)) = 1 ∧
      ∀ k, bit (x.vehicle (.inr (.inl a)) k) ≤ bit (x.vehicle depot k)) ∧
    (∀ c : F p, outflow x (.inr (.inr c)) ≤ 1 ∧ inflow x (.inr (.inr c)) = outflow x (.inr (.inr c))) ∧
    (∀ i : Visit p, (∑ k, bit (x.vehicle (.inr i) k)) = outflow x (.inr i) ∧
      (∑ k, bit (x.vehicle (.inr i) k)) ≤ 1 ∧ x.load (.inr i) ≤ d.loadCap ∧ x.arrival (.inr i) ≤ x.start (.inr i)) ∧
    (∀ i j : Visit p, ∀ k, (i ≠ j → bit (x.vehicle (.inr i) k) + bit (x.vehicle (.inr j) k) ≤
      3 - bit (x.drives depot (.inr i)) - bit (x.drives depot (.inr j))) ∧
      bit (x.vehicle (.inr i) k) + bit (x.drives (.inr i) (.inr j)) - 1 ≤ bit (x.vehicle (.inr j) k)) ∧
    (∀ i : I p, ∀ k, x.vehicle (.inr (.inl (i,false))) k = x.vehicle (.inr (.inl (i,true))) k) ∧
    (∀ i : I p, x.start (.inr (.inl (i,false))) + d.service (.inr (.inl (i,false))) ≤ x.arrival (.inr (.inl (i,true)))) ∧
    (∀ i j : N p, i ≠ finish → j ≠ depot →
      let drive := bit (x.drives i j)
      let mt := d.bigM*(1-drive)
      let duration := if isCharge i then chargeDuration d x i else d.service i
      let arrival := x.start i + duration + d.transit i j
      x.load i + d.loadChange i - d.loadCap*(1-drive) ≤ x.load j ∧
      2*drive ≤ (∑ k, (bit (x.vehicle i k) + bit (x.vehicle j k))) ∧
      (isCharge i = false → x.battery j ≤ x.battery i - d.consumption i j + mt) ∧
      (i = depot ∨ isCharge i = true → x.battery j ≤ d.batteryCap - d.consumption i j + mt) ∧
      arrival ≤ x.arrival j + mt ∧ (j ≠ finish → x.arrival j ≤ arrival + mt)) ∧
    (∀ i, 0 ≤ x.battery i ∧ x.battery i ≤ d.batteryCap ∧ 0 ≤ x.load i ∧ 0 ≤ x.arrival i ∧
      0 ≤ x.start i ∧ d.earliest i ≤ x.start i ∧ x.start i ≤ d.latest i) ∧
    (∀ i j, x.arrival j - x.arrival i ≤ d.bigM*bit (x.before i j) ∧
      (i ≠ j → bit (x.before i j) + bit (x.before j i) = 1)) ∧
    (∀ a b : I p × Bool, a ≠ b → d.physicalCustomer a = d.physicalCustomer b →
      d.bigM*(bit (x.before (.inr (.inl a)) (.inr (.inl b)))-1) ≤
      x.start (.inr (.inl b)) - x.start (.inr (.inl a)) - d.service (.inr (.inl a))) ∧
    (∀ a b : F p, a ≠ b → d.physicalCharger a = d.physicalCharger b →
      d.bigM*(bit (x.before (.inr (.inr a)) (.inr (.inr b)))-1) ≤
      x.start (.inr (.inr b)) - x.start (.inr (.inr a)) - chargeDuration d x (.inr (.inr a)))
  observe := fun _ x => x
  value := fun d x => d.distanceWeight * (∑ i, ∑ j, d.distance i j * bit (x.drives i j)) +
    d.waitWeight * (∑ i : Visit p, (x.start (.inr i) - x.arrival (.inr i)))
  sense := .min
end
end WholeReference
