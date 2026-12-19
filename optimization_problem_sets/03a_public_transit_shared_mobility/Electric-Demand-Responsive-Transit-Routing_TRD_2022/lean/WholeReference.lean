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
  trips : Nat
abbrev Depot (p : Parameter) := Fin p.depots
abbrev Rider (p : Parameter) := Fin p.riders
abbrev Bus (p : Parameter) := Fin p.buses
abbrev Trip (p : Parameter) := Fin (p.trips+1)
abbrev Node (p : Parameter) := Sum (Depot p) (Rider p)
structure Input (p : Parameter) where
  initial : Bus p → Depot p
  destination : Rider p → Depot p
  code : Depot p → ℝ
  people : Rider p → ℝ
  due : Rider p → ℝ
  travel : Node p → Node p → ℝ
  charger : Depot p → Bool
  seats : ℝ
  battery : ℝ
  low : ℝ
  high : ℝ
  rate : ℝ
  bigM : ℝ
  maxInterval : ℝ
  bodyMass : ℝ
  paxMass : ℝ
  alphaPerHour : ℝ
  betaPerHour : ℝ
  cost : Fin 5 → ℝ
structure Plan (p : Parameter) where
  vehicle : Bus p → Bool
  dispatch : Bus p → Trip p → Bool
  ends : Bus p → Trip p → Depot p → Bool
  assignment : Bus p → Trip p → Rider p → Bool
  arc : Bus p → Trip p → Node p → Node p → Bool
  time : Bus p → Trip p → Node p → ℝ
  charge : Bus p → Trip p → ℝ
  waitTime : Bus p → Trip p → ℝ
structure Decision (p : Parameter) extends Plan p where
  chargerFlag : Bus p → Trip p → Bool
  depSOC : Bus p → Trip p → ℝ
  arrSOC : Bus p → Trip p → ℝ
  terminal : Bus p → ℝ
  load : Bus p → Trip p → Node p → Node p → ℝ
  order : Rider p → ℝ
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def soc {p : Parameter} (d : Input p) (s : ℝ) := 0 ≤ s ∧ s ≤ 1 ∧ d.low ≤ s ∧ s ≤ d.high
def duration {p : Parameter} (d : Input p) (x : Plan p) (k : Bus p) (i : Trip p) : ℝ :=
  ∑ n, ∑ m, d.travel n m * bit (x.arc k i n m)
def energy {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p) : ℝ :=
  let a := d.alphaPerHour/60
  let b := d.betaPerHour/60
  (∑ h : Depot p, ∑ q : Rider p, (a*d.bodyMass+b)*bit (x.arc k i (.inl h) (.inr q))*d.travel (.inl h) (.inr q)) +
  ∑ q : Rider p, ∑ n : Node p, (a*(d.paxMass*x.load k i (.inr q) n+d.bodyMass*bit (x.arc k i (.inr q) n)) +
                                  b*bit (x.arc k i (.inr q) n))*d.travel (.inr q) n

def route {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p) : Prop :=
  let ac := x.arc k i
  let y := x.ends k i
  let z := x.assignment k i
  let t := x.time k i
  let load := x.load k i
  let m := d.bigM
  (i.val = 0 → x.charge k i = 0 ∧ x.dispatch k i = false ∧ (∀ h, (y h = true ↔ h=d.initial k) ∧ t (.inl h) = 0) ∧
    (∀ q, z q = false) ∧ (∀ u v, ac u v = false)) ∧
  (i.val ≠ 0 → bit (x.dispatch k i) ≤ bit (x.vehicle k) ∧ (∑ h, bit (y h)) ≤ bit (x.dispatch k i)) ∧
  (∀ u, 0 ≤ t u ∧ ac u u = false) ∧ (∀ h h' : Depot p, ac (.inl h) (.inl h') = false) ∧
  (∀ h, t (.inl h) ≤ m*bit (y h) ∧ ∀ q, load (.inl h) (.inr q) = 0) ∧
  (∀ q, t (.inr q) ≤ m*bit (z q) ∧ (i.val ≠ 0 →
    bit (z q) ≤ bit (x.dispatch k i) ∧ |(∑ h, d.code h*bit (y h)) - d.code (d.destination q)| ≤ m*(1-bit (z q)) ∧
    (∑ n, bit (ac n (.inr q))) = bit (z q) ∧ (∀ n, bit (ac n (.inr q)) ≤ bit (z q) ∧ bit (ac (.inr q) n) ≤ bit (z q))) ∧
    (∑ n, bit (ac n (.inr q))) = ∑ n, bit (ac (.inr q) n)) ∧
  (∑ q, d.people q * bit (z q)) ≤ d.seats ∧
  (∀ u v, 0 ≤ load u v ∧ load u v ≤ m*bit (ac u v)) ∧
  (∀ q, (∑ u, load u (.inr q)) + d.people q*(∑ u, bit (ac u (.inr q))) = ∑ v, load (.inr q) v) ∧
  (∀ q r : Rider p, x.order q-x.order r+((p.riders:ℝ)+2)*bit (ac (.inr q) (.inr r)) ≤ (p.riders:ℝ)+1 ∧
    |t (.inr r)-t (.inr q)-d.travel (.inr q) (.inr r)| ≤ m*(1-bit (ac (.inr q) (.inr r)))) ∧
  ∀ q h, |t (.inl h)-t (.inr q)-d.travel (.inr q) (.inl h)| ≤ m*(1-bit (ac (.inr q) (.inl h)))

def electricity {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i : Trip p) : Prop :=
  let b := bit (x.chargerFlag k i)
  let c := x.charge k i
  let residual := (d.high-x.arrSOC k i)*d.battery/d.rate-c
  0 ≤ c ∧ 0 ≤ x.waitTime k i ∧ (∀ h, c ≤ bit (d.charger h)*d.bigM) ∧ soc d (x.depSOC k i) ∧ soc d (x.arrSOC k i) ∧
  (i.val = 1 → x.depSOC k i = d.high) ∧ (i.val ≠ 0 → 1-b ≤ residual ∧ residual ≤ b+d.bigM*(1-b) ∧ x.waitTime k i ≤ b*d.bigM) ∧
  0 ≤ energy d x k i ∧ 0 ≤ duration d x.toPlan k i ∧ x.arrSOC k i*d.battery = x.depSOC k i*d.battery-energy d x k i ∧
  (i.val = p.trips → x.terminal k*d.battery = x.arrSOC k i*d.battery+d.rate*c)

def consecutive {p : Parameter} (d : Input p) (x : Decision p) (k : Bus p) (i j : Trip p) : Prop :=
  let ac := x.arc k j
  let m := d.bigM
  let slack := m*(1-bit (x.dispatch k j))
  let leave := fun h => x.time k i (.inl h)+x.charge k i+x.waitTime k i
  x.depSOC k j*d.battery = x.arrSOC k i*d.battery + d.rate*x.charge k i ∧
  (∀ h g, |leave h+duration d x.toPlan k j-x.time k j (.inl g)| ≤ m*(2-bit (x.ends k i h)-bit (x.ends k j g)) ∧
     x.time k j (.inl g)-x.time k i (.inl h) ≤ d.maxInterval) ∧
  ∀ h, |(∑ q : Rider p, bit (ac (.inl h) (.inr q)))-bit (x.ends k i h)| ≤ slack ∧
    |(∑ q : Rider p, bit (ac (.inr q) (.inl h)))-bit (x.ends k j h)| ≤ slack ∧
    ∀ q, |x.time k j (.inr q)-leave h-d.travel (.inl h) (.inr q)| ≤ m*(1-bit (ac (.inl h) (.inr q)))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => 0 < d.battery ∧ 0 < d.rate ∧ 0 ≤ d.bigM ∧ Function.Injective d.code ∧
    (∀ q, 0 ≤ d.people q) ∧ ∀ n m, 0 ≤ d.travel n m
  feasible := fun d x => (∀ q, 0 ≤ x.order q ∧ (∑ k, ∑ i, bit (x.assignment k i q))=1) ∧
    (∀ k, soc d (x.terminal k)) ∧ (∀ k i, route d x k i ∧ electricity d x k i) ∧
    ∀ k i j, i.val+1=j.val → consecutive d x k i j
  observe := fun _ x => x.toPlan
  value := fun d x => (∑ k, d.cost 0*bit (x.vehicle k)) + ∑ k, ∑ i,
    (d.cost 1*bit (x.dispatch k i) + (∑ q, d.cost 2*d.people q*|x.time k i (.inr q)-d.due q*bit (x.assignment k i q)|) +
     d.cost 3*duration d x.toPlan k i + d.cost 4*x.charge k i)
  sense := .min

end
end WholeReference
