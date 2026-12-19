import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  jobs : Nat
  orders : Nat
  couriers : Nat
  drones : Nat
abbrev A (p : Parameter) := Fin p.jobs
abbrev O (p : Parameter) := Fin p.orders
abbrev C (p : Parameter) := Fin p.couriers
abbrev D (p : Parameter) := Fin p.drones
structure Input (p : Parameter) where
  order : A p → O p
  pickup : A p → Bool
  revenue : O p → ℝ
  courierRate : C p → ℝ
  droneRate : D p → ℝ
  courierReady : C p → ℝ
  droneReady : D p → ℝ
  courierLimit : C p → ℝ
  droneLimit : D p → ℝ
  duration : A p → ℝ
  -- none in the left slot is the courier origin, in the right slot the end.
  deadhead : C p → Option (A p) → Option (A p) → ℝ
  droneApproach : D p → A p → ℝ
  flightTime : A p → A p → ℝ
  latest : A p → ℝ
structure Plan (p : Parameter) where
  selected : A p → Bool
  link : C p → Option (A p) → Option (A p) → Bool
  flight : D p → A p → A p → Bool
  courierTime : A p → ℝ
  endTime : C p → ℝ
  droneTime : A p → ℝ
  groundTotal : C p → ℝ
  airTotal : D p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def pair {p : Parameter} (d : Input p) (a b : A p) : Prop :=
  d.pickup a = true ∧ d.pickup b = false ∧ d.order a = d.order b
private def horizon {p : Parameter} (d : Input p) : ℝ :=
  if p.jobs = 0 then 0 else Classical.epsilon (fun v : ℝ => (∃ a, v = d.latest a) ∧ ∀ a, d.latest a ≤ v)
private def accepted {p : Parameter} (d : Input p) (x : Plan p) (o : O p) (side : Bool) : ℝ :=
  ∑ a, if d.order a = o ∧ d.pickup a = side then bit (x.selected a) else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ o, 0 ≤ d.revenue o) ∧ (∀ r, 0 ≤ d.courierRate r ∧ 0 ≤ d.courierReady r ∧
    d.deadhead r none none = 0) ∧ (∀ h, 0 ≤ d.droneRate h ∧ 0 ≤ d.droneReady h) ∧
    (∀ a, 0 < d.duration a ∧ 0 ≤ d.latest a) ∧ (∀ r a b, 0 ≤ d.deadhead r a b) ∧
    (∀ h a, d.pickup a = true → 0 ≤ d.droneApproach h a) ∧ (∀ a b, pair d a b → 0 ≤ d.flightTime a b)
  feasible := fun d x =>
    (∀ o, accepted d x o true ≤ 1 ∧ accepted d x o true = accepted d x o false) ∧
    (∀ h a b, x.flight h a b = true → pair d a b) ∧
    (∀ h, (∑ a, ∑ b, bit (x.flight h a b)) ≤ 1) ∧
    (∀ a b, pair d a b → bit (x.selected a) + bit (x.selected b) - 1 ≤ (∑ h, bit (x.flight h a b)) ∧
      x.droneTime a + d.flightTime a b - (horizon d + d.flightTime a b) *
      (1 - (∑ h, bit (x.flight h a b))) ≤ x.droneTime b) ∧
    (∀ h a, d.pickup a = true → (d.droneReady h + d.droneApproach h a) *
      (∑ b, bit (x.flight h a b)) ≤ x.droneTime a) ∧
    (∀ h, x.airTotal h = (∑ a, ∑ b, (d.droneApproach h a + d.flightTime a b) * bit (x.flight h a b)) ∧
      0 ≤ x.airTotal h ∧ x.airTotal h ≤ d.droneLimit h) ∧
    (∀ r a, x.link r (some a) (some a) = false) ∧
    (∀ a, bit (x.selected a) = ∑ r, ∑ b, bit (x.link r (some a) b)) ∧
    (∀ r, (∑ b, bit (x.link r none b)) = 1 ∧ (∑ a, bit (x.link r a none)) = 1) ∧
    (∀ r a, (∑ b, bit (x.link r (some a) b)) = (∑ b, bit (x.link r b (some a))) ∧
      (∑ b, bit (x.link r (some a) b)) ≤ 1 ∧ (d.courierReady r + d.deadhead r none (some a)) *
        bit (x.link r none (some a)) ≤ x.courierTime a) ∧
    (∀ r a (b : Option (A p)), b ≠ some a →
      x.courierTime a + d.duration a + d.deadhead r (some a) b -
      (d.latest a + d.duration a + d.deadhead r (some a) b) * (1 - bit (x.link r (some a) b)) ≤
      b.elim (x.endTime r) x.courierTime) ∧
    (∀ r, x.groundTotal r = (∑ a : Option (A p), ∑ b : Option (A p),
      (a.elim 0 d.duration + d.deadhead r a b) * bit (x.link r a b)) ∧
      0 ≤ x.groundTotal r ∧ x.groundTotal r ≤ d.courierLimit r ∧ 0 ≤ x.endTime r) ∧
    (∀ a, (d.pickup a = true → x.courierTime a + d.duration a * bit (x.selected a) ≤ x.droneTime a) ∧
      (d.pickup a = false → x.droneTime a ≤ x.courierTime a) ∧ 0 ≤ x.courierTime a ∧
      x.courierTime a ≤ d.latest a * bit (x.selected a) ∧ 0 ≤ x.droneTime a ∧ x.droneTime a ≤ horizon d)
  observe := fun _ x => x
  value := fun d x => (∑ o, d.revenue o * accepted d x o true) -
    (∑ r, d.courierRate r * x.groundTotal r) - (∑ h, d.droneRate h * x.airTotal h)
  sense := .max
end
end WholeReference
