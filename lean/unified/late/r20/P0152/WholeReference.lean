import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  depots : Nat
  riders : Nat
  buses : Nat
  trips : Fin buses → Nat
abbrev Depot (p : Parameter) := Fin p.depots
abbrev Rider (p : Parameter) := Fin p.riders
abbrev Bus (p : Parameter) := Fin p.buses
abbrev Trip (p : Parameter) (k : Bus p) := Fin (p.trips k+1)
abbrev Node (p : Parameter) := Sum (Depot p) (Rider p)
structure Input (p : Parameter) where
  initial : Bus p → Depot p
  destination : Rider p → Depot p
  code : Depot p → ℝ
  people : Rider p → ℝ
  due : Rider p → ℝ
  travel : Node p → Node p → ℝ
  charger : Depot p → Bool
  seats : Bus p → ℝ
  battery : Bus p → ℝ
  low : Bus p → ℝ
  high : Bus p → ℝ
  rate : Bus p → ℝ
  bigM : ℝ
  maxInterval : ℝ
  bodyMass : Bus p → ℝ
  paxMass : ℝ
  alphaPerHour : Bus p → ℝ
  betaPerHour : Bus p → ℝ
  vehicleCost : Bus p → ℝ
  tripCost : Bus p → ℝ
  cost : Fin 3 → ℝ
structure Plan (p : Parameter) where
  vehicle : Bus p → Bool
  dispatch : (k : Bus p) → Trip p k → Bool
  ends : (k : Bus p) → Trip p k → Depot p → Bool
  assignment : (k : Bus p) → Trip p k → Rider p → Bool
  arc : (k : Bus p) → Trip p k → Node p → Node p → Bool
  time : (k : Bus p) → Trip p k → Node p → ℝ
  charge : (k : Bus p) → Trip p k → ℝ
  waitTime : (k : Bus p) → Trip p k → ℝ
structure Decision (p : Parameter) extends Plan p where
  chargerFlag : (k : Bus p) → Trip p k → Bool
  depSOC : (k : Bus p) → Trip p k → ℝ
  arrSOC : (k : Bus p) → Trip p k → ℝ
  terminal : Bus p → ℝ
  load : (k : Bus p) → Trip p k → Node p → Node p → ℝ
  order : Rider p → ℝ
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def soc {p : Parameter} (d : Input p) (k : Bus p) (s : ℝ) := 0 ≤ s ∧ s ≤ 1 ∧ d.low k ≤ s ∧ s ≤ d.high k
def duration {p : Parameter} (d : Input p) (x : Plan p) (k : Bus p) (i : Trip p k) : ℝ :=
  (∑ h : Depot p, ∑ q : Rider p, d.travel (.inl h) (.inr q) * bit (x.arc k i (.inl h) (.inr q))) +
  (∑ h : Depot p, ∑ q : Rider p, d.travel (.inr q) (.inl h) * bit (x.arc k i (.inr q) (.inl h))) +
  ∑ q : Rider p, ∑ r : Rider p, d.travel (.inr q) (.inr r) * bit (x.arc k i (.inr q) (.inr r))
def energy {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) : ℝ :=
  let a := d.alphaPerHour k/60
  let b := d.betaPerHour k/60
  (∑ h : Depot p, ∑ q : Rider p, (a*d.bodyMass k+b)*bit (x.arc k i (.inl h) (.inr q))*d.travel (.inl h) (.inr q)) +
  ∑ q : Rider p, ∑ n : Node p, (a*(d.paxMass*x.load k i (.inr q) n+d.bodyMass k*bit (x.arc k i (.inr q) n)) +
                                  b*bit (x.arc k i (.inr q) n))*d.travel (.inr q) n

def route {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) : Prop :=
  let ac := x.arc k i
  let y := x.ends k i
  let z := x.assignment k i
  let t := x.time k i
  let load := x.load k i
  let m := d.bigM
  bit (x.dispatch k i) ≤ bit (x.vehicle k) ∧ (∑ h, bit (y h)) ≤ bit (x.dispatch k i) ∧
  (∀ u, 0 ≤ t u ∧ ac u u = false) ∧ (∀ h h' : Depot p, ac (.inl h) (.inl h') = false) ∧
  (∀ h, t (.inl h) ≤ m*bit (y h) ∧ ∀ q, load (.inl h) (.inr q) = 0) ∧
  (∀ q, t (.inr q) ≤ m*bit (z q) ∧
    bit (z q) ≤ bit (x.dispatch k i) ∧ |(∑ h, d.code h*bit (y h)) - d.code (d.destination q)| ≤ m*(1-bit (z q)) ∧
    (∑ n, bit (ac n (.inr q))) = bit (z q) ∧ (∀ n, bit (ac n (.inr q)) ≤ bit (z q) ∧ bit (ac (.inr q) n) ≤ bit (z q)) ∧
    (∑ n, bit (ac n (.inr q))) = ∑ n, bit (ac (.inr q) n)) ∧
  (∑ q, d.people q * bit (z q)) ≤ d.seats k ∧
  (∀ u v, 0 ≤ load u v ∧ load u v ≤ m*bit (ac u v)) ∧
  (∀ q, (∑ u, load u (.inr q)) + d.people q*(∑ u, bit (ac u (.inr q))) = ∑ v, load (.inr q) v) ∧
  (∀ q r : Rider p, x.order q-x.order r+((p.riders:ℝ)+2)*bit (ac (.inr q) (.inr r)) ≤ (p.riders:ℝ)+1 ∧
    |t (.inr r)-t (.inr q)-d.travel (.inr q) (.inr r)| ≤ m*(1-bit (ac (.inr q) (.inr r)))) ∧
  ∀ q h, |t (.inl h)-t (.inr q)-d.travel (.inr q) (.inl h)| ≤ m*(1-bit (ac (.inr q) (.inl h)))

-- Slot zero records location and charging controls only; no rider trip
-- variables, arrival arcs, travel-time bands or load updates apply there.
def firstPlace {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) :=
  x.charge k 0 = 0 ∧ x.dispatch k 0 = false ∧
  (∀ h, (x.ends k 0 h = true ↔ h=d.initial k) ∧ x.time k 0 (.inl h) = 0) ∧
  (∀ q, x.assignment k 0 q = false ∧ x.time k 0 (.inr q) = 0) ∧
  (∀ u v, x.arc k 0 u v = false) ∧ x.arrSOC k 0 = d.high k

def chargeRule {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) :=
  let b := bit (x.chargerFlag k i)
  let c := x.charge k i
  let residual := (d.high k-x.arrSOC k i)*d.battery k/d.rate k-c
  0 ≤ c ∧ 0 ≤ x.waitTime k i ∧ (∀ h, c ≤ bit (d.charger h)*d.bigM) ∧
  1-b ≤ residual ∧ residual ≤ b+d.bigM*(1-b) ∧ x.waitTime k i ≤ b*d.bigM

def electricity {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p k) : Prop :=
  soc d k (x.depSOC k i) ∧ soc d k (x.arrSOC k i) ∧
  (i.val = 1 → x.depSOC k i = d.high k) ∧
  0 ≤ energy d x k i ∧ 0 ≤ duration d x.toPlan k i ∧
  x.arrSOC k i*d.battery k = x.depSOC k i*d.battery k-energy d x k i

def consecutive {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i j : Trip p k) : Prop :=
  let ac := x.arc k j
  let m := d.bigM
  let slack := m*(1-bit (x.dispatch k j))
  let leave := fun h => x.time k i (.inl h)+x.charge k i+x.waitTime k i
  x.depSOC k j*d.battery k = x.arrSOC k i*d.battery k + d.rate k*x.charge k i ∧
  (∀ h g, |leave h+duration d x.toPlan k j-x.time k j (.inl g)| ≤ m*(2-bit (x.ends k i h)-bit (x.ends k j g)) ∧
     x.time k j (.inl g)-x.time k i (.inl h) ≤ d.maxInterval) ∧
  ∀ h, |(∑ q : Rider p, bit (ac (.inl h) (.inr q)))-bit (x.ends k i h)| ≤ slack ∧
    |(∑ q : Rider p, bit (ac (.inr q) (.inl h)))-bit (x.ends k j h)| ≤ slack ∧
    ∀ q, |x.time k j (.inr q)-leave h-d.travel (.inl h) (.inr q)| ≤ m*(1-bit (ac (.inl h) (.inr q)))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ k, 0 < d.battery k ∧ 0 < d.rate k ∧ 0 ≤ d.seats k ∧ 0 ≤ d.low k ∧ d.low k ≤ d.high k ∧ d.high k ≤ 1) ∧ 0 ≤ d.bigM ∧ Function.Injective d.code ∧
    (∀ q, 0 ≤ d.people q) ∧ ∀ n m, 0 ≤ d.travel n m
  feasible := fun d x =>
    (∀ q, 0 ≤ x.order q ∧ (∑ k, ∑ i : Fin (p.trips k), bit (x.assignment k i.succ q))=1) ∧
    (∀ k, firstPlace d x k ∧ soc d k (x.terminal k) ∧
      x.terminal k*d.battery k = x.arrSOC k (Fin.last (p.trips k))*d.battery k +
        d.rate k*x.charge k (Fin.last (p.trips k))) ∧
    (∀ k i, chargeRule d x k i) ∧
    ∀ k (a : Fin (p.trips k)), route d x k a.succ ∧ electricity d x k a.succ ∧
        consecutive d x k a.castSucc a.succ
  observe := fun _ x => x.toPlan
  value := fun d x => (∑ k, d.vehicleCost k*bit (x.vehicle k)) + ∑ k, ∑ a : Fin (p.trips k),
    (d.tripCost k*bit (x.dispatch k a.succ) +
     (∑ q, d.cost 0*d.people q*|x.time k a.succ (.inr q)-d.due q*bit (x.assignment k a.succ q)|) +
     d.cost 1*duration d x.toPlan k a.succ + d.cost 2*x.charge k a.succ)
  sense := .min

end
end WholeReference
