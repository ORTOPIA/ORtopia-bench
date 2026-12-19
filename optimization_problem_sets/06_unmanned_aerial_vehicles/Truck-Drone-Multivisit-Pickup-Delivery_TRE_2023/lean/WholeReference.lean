import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  customers : Nat
  rigs : Nat
abbrev I (p : Parameter) := Fin p.customers
abbrev K (p : Parameter) := Fin p.rigs
abbrev N (p : Parameter) := Sum Bool (I p)
private def depot {p : Parameter} : N p := .inl false
private def finish {p : Parameter} : N p := .inl true
private def arc {p : Parameter} (a b : N p) : Prop := a ≠ finish ∧ b ≠ depot ∧ a ≠ b
structure Input (p : Parameter) where
  eligible : I p → Bool
  horizontal : N p → ℝ
  vertical : N p → ℝ
  delivery : I p → ℝ
  pickup : I p → ℝ
  truckService : I p → ℝ
  droneService : I p → ℝ
  speed : ℝ
  power : ℝ
  energyCap : ℝ
  droneCap : ℝ
  truckCap : ℝ
  tare : ℝ
  factor : ℝ
  swapTime : ℝ
  bigM : ℝ
  truckCost : ℝ
  flightCost : ℝ
  rigCost : ℝ
structure Plan (p : Parameter) where
  together : K p → N p → N p → Bool
  alone : K p → N p → N p → Bool
  fly : K p → N p → N p → Bool
  truckServes : K p → I p → Bool
  droneServes : K p → I p → Bool
  truckArr : K p → N p → ℝ
  truckDep : K p → N p → ℝ
  droneArr : K p → N p → ℝ
  droneDep : K p → N p → ℝ
  arcEnergy : K p → N p → N p → ℝ
  flyingTime : K p → N p → N p → ℝ
  hover : K p → I p → ℝ
  firstDrone : K p → I p → Bool
  payload : K p → N p → ℝ
  deliveryLoad : K p → N p → ℝ
  truckLoad : K p → N p → ℝ
  spent : K p → N p → ℝ
  position : K p → I p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def road {p : Parameter} (d : Input p) (i j : N p) := |d.horizontal i - d.horizontal j| + |d.vertical i-d.vertical j|
private def air {p : Parameter} (d : Input p) (i j : N p) : ℝ :=
  Classical.epsilon (fun z : ℝ => 0 ≤ z ∧ z^2 = (d.horizontal i-d.horizontal j)^2 + (d.vertical i-d.vertical j)^2)
private def energyM {p : Parameter} (d : Input p) : ℝ :=
  let full := fun i j => d.factor*(d.tare+d.droneCap)*air d i j
  Classical.epsilon (fun m : ℝ => (∃ i j, arc i j ∧ m = full i j) ∧ ∀ i j, arc i j → full i j ≤ m)
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def truck {p : Parameter} (x : Plan p) (k : K p) (i j : N p) := bit (x.together k i j) + bit (x.alone k i j)
private def drone {p : Parameter} (x : Plan p) (k : K p) (i j : N p) := bit (x.together k i j) + bit (x.fly k i j)
private def outgoing {p : Parameter} (edges : N p → N p → ℝ) (i : N p) := ∑ j, edges i j
private def incoming {p : Parameter} (edges : N p → N p → ℝ) (j : N p) := ∑ i, edges i j
private def flight {p : Parameter} (x : Plan p) (k : K p) (i j : N p) := bit (x.fly k i j)
private def eligibleOut {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (i : N p) :=
  ∑ j, if d.eligible j then flight x k i (.inr j) else 0
private def eligibleIn {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (j : N p) :=
  ∑ i, if d.eligible i then flight x k (.inr i) j else 0
private def within (actual target allowance : ℝ) : Prop := target-allowance ≤ actual ∧ actual ≤ target+allowance
private def hoverProduct {p : Parameter} (x : Plan p) (k : K p) : N p → ℝ
  | .inl _ => 0
  | .inr j => x.hover k j * bit (x.truckServes k j)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.power ∧ 0 < d.speed ∧ 0 < d.bigM ∧ 0 ≤ d.energyCap ∧
    0 ≤ d.droneCap ∧ 0 ≤ d.truckCap ∧ 0 ≤ d.factor ∧ 0 ≤ d.tare
  feasible := fun d x =>
    (∀ k i j, ¬arc i j → x.together k i j = false ∧ x.alone k i j = false ∧ x.fly k i j = false ∧
      x.arcEnergy k i j = 0 ∧ x.flyingTime k i j = 0) ∧
    (∀ k, outgoing (truck x k) depot = 1 ∧ incoming (truck x k) finish = 1 ∧
      outgoing (drone x k) depot = 1 ∧ incoming (drone x k) finish = 1) ∧
    (∀ i j, arc i j → (i ≠ depot ∨ j ≠ finish) → (∑ k, (truck x k i j + flight x k i j)) ≤ 1) ∧
    (∀ k j, let n : N p := .inr j
            let arr := incoming (flight x k) n
            let dep := outgoing (flight x k) n
            let t := bit (x.truckServes k j)
            let f := bit (x.droneServes k j)
            incoming (truck x k) n = t ∧ outgoing (truck x k) n = t ∧
            incoming (drone x k) n = outgoing (drone x k) n ∧
            (d.eligible j = true → 2*f ≤ arr+dep) ∧ dep ≤ t+f ∧ arr ≤ t+f ∧
            (∀ i, arc i n → flight x k i n + outgoing (truck x k) i - 1 ≤ f) ∧
            bit (x.together k depot finish) + t ≤ 1 ∧ (d.eligible j = true → bit (x.together k depot finish)+f ≤ 1)) ∧
    (∀ j, (∑ k, (bit (x.truckServes k j) + bit (x.droneServes k j))) = 1 ∧
      (d.eligible j = false → (∑ k, bit (x.truckServes k j)) = 1) ∧
      (∑ k, outgoing (flight x k) (.inr j)) ≤ 1 ∧ (∑ k, incoming (flight x k) (.inr j)) ≤ 1) ∧
    (∀ k i j, arc i j →
      let f := flight x k i j
      let energy := d.factor*(d.tare+x.payload k i)*air d i j
      within (x.truckArr k j) (x.truckDep k i + road d i j / d.speed) (d.bigM*(1-truck x k i j)) ∧
      within (x.droneArr k j) (x.droneDep k i + x.flyingTime k i j) (d.bigM*(1-f)) ∧
      x.flyingTime k i j = x.arcEnergy k i j/d.power ∧ 0 ≤ x.arcEnergy k i j ∧
      x.arcEnergy k i j ≤ d.energyCap*f ∧ energy-energyM d*(1-f) ≤ x.arcEnergy k i j ∧ x.arcEnergy k i j ≤ energy) ∧
    (∀ k i, let n : N p := .inr i
            let a := eligibleIn d x k n
            let b := eligibleOut d x k n
            let ts := bit (x.truckServes k i)
            x.truckArr k n + d.truckService i*ts + d.swapTime*a ≤ x.truckDep k n ∧
            (d.eligible i = true → within (x.droneDep k n) (x.droneArr k n+d.droneService i) (d.bigM*(1-bit (x.droneServes k i)))) ∧
            x.droneArr k n + d.swapTime - d.bigM*(3-(∑ j, bit (x.alone k j n))-a-b) ≤ x.droneDep k n ∧
            x.droneDep k n - d.bigM*(3-(∑ j, bit (x.together k j n))-b-a) ≤ x.droneArr k n ∧
            x.truckArr k n + d.swapTime*a - d.bigM*(2-ts-b) ≤ x.droneDep k n ∧
            x.droneArr k n + d.swapTime - d.bigM*(2-a-ts) ≤ x.truckDep k n ∧
            0 ≤ x.hover k i ∧ x.hover k i ≤ d.energyCap/d.power*bit (x.firstDrone k i) ∧
            x.droneArr k n - d.bigM*(1-bit (x.firstDrone k i)) ≤ x.truckArr k n ∧
            x.truckArr k n ≤ x.droneArr k n + d.bigM*bit (x.firstDrone k i) ∧
            within (x.hover k i) (x.truckArr k n-x.droneArr k n) (d.bigM*(1-bit (x.firstDrone k i))) ∧
            1 ≤ x.position k i ∧ x.position k i ≤ (p.customers : ℝ)) ∧
    (∀ k i, i ≠ finish →
      let relax := 2 - outgoing (truck x k) i - eligibleOut d x k i
      x.droneDep k i - d.bigM*relax ≤ x.truckDep k i ∧ x.spent k i ≤ d.energyCap*relax ∧
      within (x.payload k i) (x.deliveryLoad k i) (d.droneCap*relax)) ∧
    (∀ k i j, d.eligible j = true → arc i (.inr j) →
      let n : N p := .inr j
      let relax := d.bigM*(2-flight x k i n-bit (x.droneServes k j))
      x.spent k i + x.arcEnergy k i n + d.power*d.droneService j - relax ≤ x.spent k n ∧
      within (x.deliveryLoad k n) (x.deliveryLoad k i - d.delivery j) relax ∧
      within (x.payload k n) (x.payload k i - d.delivery j + d.pickup j) relax) ∧
    (∀ k i j, d.eligible i = true → arc (.inr i) j →
      let n : N p := .inr i
      let relax := 2-flight x k n j-incoming (truck x k) j
      x.spent k n + x.arcEnergy k n j + d.power*hoverProduct x k j - d.bigM*relax ≤ d.energyCap ∧
      x.deliveryLoad k n ≤ d.droneCap*relax) ∧
    (∀ k, (∑ i, bit (x.truckServes k i)*d.delivery i) + (∑ i, if d.eligible i then bit (x.droneServes k i)*d.delivery i else 0) -
      x.payload k depot*eligibleOut d x k depot ≤ x.truckLoad k depot ∧
      x.truckLoad k depot ≤ d.truckCap*(∑ i : I p, truck x k depot (.inr i))) ∧
    (∀ k i j, arc i (.inr j) →
      let n : N p := .inr j
      let center := x.truckLoad k i + d.pickup j - d.delivery j
      let a := eligibleIn d x k n
      let b := eligibleOut d x k n
      within (x.truckLoad k n) center (d.bigM*(1+b+a-truck x k i n)) ∧
      within (x.truckLoad k n) (center - x.payload k n) (d.bigM*(2+a-b-bit (x.together k i n))) ∧
      ∀ l, d.eligible l = true → arc (.inr l) n →
        within (x.truckLoad k n) (center + x.payload k (.inr l)) (d.bigM*(2+b-flight x k (.inr l) n-bit (x.alone k i n))) ∧
        within (x.truckLoad k n) (center + x.payload k (.inr l) - x.payload k n) (d.bigM*(3-flight x k (.inr l) n-b-truck x k i n))) ∧
    (∀ k i, 0 ≤ x.truckArr k i ∧ 0 ≤ x.truckDep k i ∧ 0 ≤ x.droneArr k i ∧ 0 ≤ x.droneDep k i ∧
      0 ≤ x.spent k i ∧ x.spent k i ≤ d.energyCap ∧ 0 ≤ x.truckLoad k i ∧ x.truckLoad k i ≤ d.truckCap ∧
      0 ≤ x.payload k i ∧ x.payload k i ≤ d.droneCap ∧ 0 ≤ x.deliveryLoad k i ∧ x.deliveryLoad k i ≤ d.droneCap) ∧
    (∀ k (i j : I p), i ≠ j → x.position k i + 1 - ((p.customers : ℝ)+1)*(1-truck x k (.inr i) (.inr j)) ≤ x.position k j) ∧
    (∀ k l : K p, l.val = k.val+1 → bit (x.together k depot finish) ≤ bit (x.together l depot finish))
  observe := fun _ x => x
  value := fun d x => d.truckCost*(∑ k, ∑ i, ∑ j, if i = depot ∧ j = finish then 0 else truck x k i j*road d i j) +
    d.flightCost*(∑ k, ((∑ i, ∑ j, x.arcEnergy k i j) + d.power*(∑ i, if d.eligible i then bit (x.droneServes k i)*d.droneService i else 0) +
      d.power*(∑ i, x.hover k i))) + d.rigCost*(∑ k, (1-bit (x.together k depot finish)))
  sense := .min
end
end WholeReference
