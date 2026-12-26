import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  trains : Nat
  tracks : Nat
  routes : Fin trains → Nat
  extraLegs : (j : Fin trains) → Fin (routes j) → Nat
  passengerTrains : Nat
  passengerLegs : Fin passengerTrains → Nat

abbrev Train (p : Parameter) := Fin p.trains
abbrev Route {p : Parameter} (j : Train p) := Fin (p.routes j)
abbrev Stop {p : Parameter} {j : Train p} (r : Route j) := Fin (p.extraLegs j r)
abbrev Leg {p : Parameter} {j : Train p} (r : Route j) := Fin (p.extraLegs j r + 1)
abbrev Passenger (p : Parameter) := Fin p.passengerTrains
abbrev Movement {p : Parameter} (t : Passenger p) := Fin (p.passengerLegs t)

structure Passage (p : Parameter) where
  track : Fin p.tracks
  direction : Bool

structure Input (p : Parameter) where
  freight : (j : Train p) → (r : Route j) → Leg r → Passage p
  running : (j : Train p) → (r : Route j) → Leg r → ℝ
  minimumStop : (j : Train p) → (r : Route j) → Stop r → ℝ
  extraStop : (j : Train p) → (r : Route j) → Stop r → ℝ
  passenger : (t : Passenger p) → Movement t → Passage p
  fixedDep : (t : Passenger p) → Movement t → ℝ
  fixedArr : (t : Passenger p) → Movement t → ℝ
  idealStart : Train p → ℝ
  slack : Train p → ℝ
  idealRun : Train p → ℝ
  revenue : Train p → ℝ
  deviationCost : Train p → ℝ
  waitingCost : Train p → ℝ
  detourCost : Train p → ℝ
  departureGap : ℝ
  arrivalGap : ℝ
  opposingGap : ℝ

structure Plan (p : Parameter) where
  selected : (j : Train p) → Route j → Bool
  depart : (j : Train p) → (r : Route j) → Leg r → Nat
  arrive : (j : Train p) → (r : Route j) → Leg r → Nat
  waitTime : (j : Train p) → (r : Route j) → Stop r → Nat
  deviation : (j : Train p) → Route j → ℝ

def orderSafe {p : Parameter} (d : Input p) (u v : Passage p) (s e s' e' : ℝ) : Prop :=
  u.track = v.track → if u.direction = v.direction then
    (s+d.departureGap ≤ s' ∧ e+d.arrivalGap ≤ e') ∨
    (s'+d.departureGap ≤ s ∧ e'+d.arrivalGap ≤ e)
  else e+d.opposingGap ≤ s' ∨ e'+d.opposingGap ≤ s

-- A disjunction is the projection of the private binary precedence variable.
-- Passenger times are data. Inter-train conflicts belong in feasibility.
def accepts {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.departureGap ∧ 0 ≤ d.arrivalGap ∧ 0 ≤ d.opposingGap ∧
  (∀ t, 0 < p.passengerLegs t) ∧
  (∀ j, 0 ≤ d.slack j ∧ 0 ≤ d.idealRun j ∧ 0 ≤ d.revenue j ∧ 0 ≤ d.deviationCost j ∧
    0 ≤ d.waitingCost j ∧ 0 ≤ d.detourCost j) ∧
  (∀ j r e, 0 ≤ d.running j r e) ∧
  (∀ j r k, 0 ≤ d.minimumStop j r k ∧ 0 ≤ d.extraStop j r k)

def passengerSafe {p : Parameter} (d : Input p) : Prop :=
  ∀ t t', t ≠ t' → ∀ e e',
    orderSafe d (d.passenger t e) (d.passenger t' e')
      (d.fixedDep t e) (d.fixedArr t e) (d.fixedDep t' e') (d.fixedArr t' e')

def routeRules {p : Parameter} (d : Input p) (x : Plan p) (j : Train p) (r : Route j) : Prop :=
  let y : ℝ := if x.selected j r then 1 else 0
  let departure : ℝ := x.depart j r 0
  let diff : ℝ := (departure : ℝ) - (d.idealStart j * y : ℝ)
  (∀ e, (x.depart j r e : ℝ) ≤ 1440*y ∧ x.arrive j r e ≤ 1440 ∧
    (x.arrive j r e : ℝ) = (x.depart j r e : ℝ) + d.running j r e*y) ∧
  max 0 (d.idealStart j - d.slack j)*y ≤ departure ∧ departure ≤ min 1440 (d.idealStart j + d.slack j)*y ∧
  0 ≤ x.deviation j r ∧ diff ≤ x.deviation j r ∧ -diff ≤ x.deviation j r ∧
  x.deviation j r ≤ (d.slack j*y : ℝ) ∧
  (∀ k : Stop r, d.minimumStop j r k*y ≤ x.waitTime j r k ∧
    (x.waitTime j r k : ℝ) ≤ (d.minimumStop j r k + d.extraStop j r k)*y ∧
    x.depart j r k.succ = x.arrive j r k.castSucc + x.waitTime j r k)

noncomputable def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  passengerSafe d ∧
  (∀ j, (∑ r, if x.selected j r then 1 else 0 : Nat) ≤ 1) ∧
  (∀ j r, routeRules d x j r) ∧
  (∀ j j', j ≠ j' → ∀ r r', x.selected j r = true → x.selected j' r' = true →
    ∀ e e', orderSafe d (d.freight j r e) (d.freight j' r' e')
      (x.depart j r e) (x.arrive j r e) (x.depart j' r' e') (x.arrive j' r' e')) ∧
  (∀ j r, x.selected j r = true → ∀ e t a, orderSafe d (d.freight j r e) (d.passenger t a)
    (x.depart j r e) (x.arrive j r e) (d.fixedDep t a) (d.fixedArr t a))

noncomputable def revenue {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  ∑ j, ∑ r, let y : ℝ := if x.selected j r then 1 else 0
            (d.revenue j*y - d.deviationCost j*x.deviation j r -
             d.waitingCost j*(∑ s, ((x.waitTime j r s : ℝ) - d.minimumStop j r s*y)) -
             d.detourCost j*((∑ e, (d.running j r e : ℝ)) - d.idealRun j)*y)

abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := accepts
  feasible := feasible
  observe := fun _ x => x
  value := revenue
  sense := .max

end WholeReference
