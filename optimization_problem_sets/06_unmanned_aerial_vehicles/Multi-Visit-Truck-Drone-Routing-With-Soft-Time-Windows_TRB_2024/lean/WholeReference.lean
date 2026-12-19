import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  customers : Nat
  pairs : Nat
  extraScenarios : Nat
abbrev Node (p : Parameter) := Fin (p.customers+2)
abbrev Pair (p : Parameter) := Fin p.pairs
abbrev Scenario (p : Parameter) := Fin (p.extraScenarios+1)
def depot {p : Parameter} : Node p := 0
def terminal {p : Parameter} : Node p := Fin.last _
def cust {p : Parameter} (i : Node p) := i ≠ depot ∧ i ≠ terminal
def arc {p : Parameter} (i j : Node p) := i ≠ terminal ∧ j ≠ depot ∧ i ≠ j
structure Input (p : Parameter) where
  eligible : Finset (Node p)
  road : Node p → Node p → ℝ
  flight : Node p → Node p → ℝ
  speed : Scenario p → Node p → Node p → ℝ
  airSpeed : ℝ
  battery : ℝ
  truckCap : ℝ
  droneCap : ℝ
  bigM : ℝ
  demand : Node p → ℝ
  service : Node p → ℝ
  airService : Node p → ℝ
  low : Node p → ℝ
  high : Node p → ℝ
  launch : ℝ
  retrieve : ℝ
  latest : ℝ
  roadCost : ℝ
  airCost : ℝ
  fixedCost : ℝ
  earlyCost : ℝ
  lateCost : ℝ
  returnCost : Pair p → ℝ
abbrev BitArc (p : Parameter) := Pair p → Node p → Node p → Bool
structure Plan (p : Parameter) where
  together : BitArc p
  truck : BitArc p
  drone : BitArc p
  servedByDrone : Pair p → Node p → Bool
  deploy : Pair p → Bool
  waiting : Scenario p → Pair p → Node p → ℝ
structure Decision (p : Parameter) extends Plan p where
  payload : Pair p → Node p → ℝ
  energy : Pair p → Node p → ℝ
  truckTime : Scenario p → Pair p → Node p → ℝ
  droneTime : Scenario p → Pair p → Node p → ℝ
  ready : Scenario p → Pair p → Node p → ℝ
  serve : Scenario p → Node p → ℝ
  early : Scenario p → Node p → ℝ
  late : Scenario p → Node p → ℝ
  returnLate : Scenario p → Pair p → ℝ
  before : Scenario p → Node p → Bool
  afterWindow : Scenario p → Node p → Bool
  retrieval : Scenario p → Pair p → Node p → Bool
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def box (a x b : ℝ) := a ≤ x ∧ x ≤ b
def within (x u delta : ℝ) := |x-u| ≤ delta
def inFlow {p : Parameter} (a : BitArc p) (k : Pair p) (j : Node p) := ∑ i, bit (a k i j)
def outFlow {p : Parameter} (a : BitArc p) (k : Pair p) (i : Node p) := ∑ j, bit (a k i j)
def enters {p : Parameter} (x : Plan p) (k : Pair p) (i : Node p) := inFlow x.together k i + inFlow x.truck k i
def fliesOut {p : Parameter} (d : Input p) (x : Plan p) (k : Pair p) (i : Node p) := ∑ j ∈ d.eligible, bit (x.drone k i j)
def fliesIn {p : Parameter} (d : Input p) (x : Plan p) (k : Pair p) (i : Node p) := ∑ j ∈ d.eligible, bit (x.drone k j i)
def routing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k i j, ¬arc i j → x.together k i j=false ∧ x.truck k i j=false ∧ x.drone k i j=false) ∧
  (∀ k i, i ∉ d.eligible → x.servedByDrone k i = false) ∧
  (∀ k, (∀ mode ∈ [x.truck,x.drone], outFlow x.together k depot + outFlow mode k depot = 1 ∧
    inFlow x.together k terminal + inFlow mode k terminal = 1 ∧
    ∀ i, cust i → inFlow x.together k i+inFlow mode k i=outFlow x.together k i+outFlow mode k i) ∧
    (∑ i : Node p, if i ≠ depot ∧ i ≠ terminal then enters x k i + bit (x.servedByDrone k i) else 0) ≤ p.customers*bit (x.deploy k) ∧
    (∑ i : Node p, if i ≠ depot ∧ i ≠ terminal then (enters x k i+bit (x.servedByDrone k i))*d.demand i else 0) ≤ d.truckCap) ∧
  ∀ i, cust i → (∑ k, (enters x k i+bit (x.servedByDrone k i))) = 1 ∧
    (∑ k, inFlow x.drone k i) ≤ 1 ∧ (∑ k, outFlow x.drone k i) ≤ 1 ∧
    ∀ k, let z := bit (x.servedByDrone k i)
         (i ∈ d.eligible → 2*z ≤ inFlow x.drone k i+outFlow x.drone k i) ∧
         inFlow x.drone k i-z ≤ inFlow x.truck k i ∧ outFlow x.drone k i-z ≤ outFlow x.truck k i
def flyTime {p : Parameter} (d : Input p) (i j : Node p) := d.flight i j/d.airSpeed
def resources {p : Parameter} (d : Input p) (x : Decision p) (k : Pair p) : Prop :=
  (∀ i, box 0 (x.payload k i) d.droneCap ∧ box 0 (x.energy k i) d.battery ∧
     (i ≠ terminal → x.energy k i ≤ d.battery*(2-outFlow x.truck k i-fliesOut d x.toPlan k i))) ∧
  ∀ i j, arc i j →
    let a := bit (x.drone k i j)
    let relax := d.bigM*(2-a-bit (x.servedByDrone k j))
    (j ∈ d.eligible → within (x.payload k j) (x.payload k i-d.demand j) relax ∧
      within (x.energy k j) (x.energy k i+flyTime d i j+d.airService j) relax) ∧
    (i ∈ d.eligible → x.payload k i ≤ d.bigM*(2-inFlow x.truck k j-a) ∧
      x.energy k i+flyTime d i j-d.bigM*(2-a-inFlow x.truck k j) ≤ d.battery)
def timing {p : Parameter} (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) (i j : Node p) : Prop :=
  let m := d.bigM
  let a := bit (x.drone k i j)
  let b := bit (x.together k i j)+bit (x.truck k i j)
  let outT := outFlow x.truck k i
  let inD := fliesIn d x.toPlan k i
  let outD := fliesOut d x.toPlan k i
  let air := flyTime d i j
  let road := d.road i j/d.speed s i j
  let start := x.serve s i + d.service i
  let ready := x.ready s k i + d.retrieve
  let wait := x.waiting s k i
  (i ∈ d.eligible → within (x.droneTime s k j) (x.serve s i+d.airService i+air) (m*(2-a-bit (x.servedByDrone k i)))) ∧
  (j ∈ d.eligible → within (x.droneTime s k j) (ready+d.launch+air) (m*(3-outT-a-inD)) ∧
                    within (x.droneTime s k j) (start+d.launch+air) (m*(2-outT-a+inD))) ∧
  within (x.truckTime s k j) (ready+d.launch*outD+wait+road) (m*(2-b-inD)) ∧
  within (x.truckTime s k j) (start+d.launch*outD+wait+road) (m*(1-b+inD))
def serviceTime {p : Parameter} (d : Input p) (x : Decision p) (s : Scenario p) (i : Node p) : Prop :=
  let t := x.serve s i
  let e := x.early s i
  let l := x.late s i
  let a := bit (x.before s i)
  let b := bit (x.afterWindow s i)
  let m := d.bigM
  0 ≤ t ∧ (cust i → 0 ≤ e ∧ 0 ≤ l ∧ t-d.low i ≤ m*(1-a) ∧ e ≤ m*a ∧
    box (d.low i-t) e (d.low i-t+m*(1-a)) ∧ d.high i-t ≤ m*(1-b) ∧ l ≤ m*b ∧
    box (t-d.high i) l (t-d.high i+m*(1-b)) ∧ a+b ≤ 1) ∧
  ∀ k, let truck := x.truckTime s k i
       let drone := x.droneTime s k i
       let ready := x.ready s k i
       let h := bit (x.retrieval s k i)
       0 ≤ truck ∧ 0 ≤ drone ∧ 0 ≤ ready ∧ 0 ≤ x.waiting s k i ∧
       (i ∈ d.eligible → within t drone (m*(1-bit (x.servedByDrone k i)))) ∧
       (cust i → within t truck (m*(1-enters x.toPlan k i)) ∧
         drone-truck-d.service i ≤ m*(1-h) ∧ box drone ready (drone+m*h) ∧
         box (truck+d.service i) ready (truck+d.service i+m*(1-h)))
def endDay {p : Parameter} (d : Input p) (x : Decision p) (s : Scenario p) (k : Pair p) : Prop :=
  let endT := ∑ i : Node p, if i ≠ depot ∧ i ≠ terminal then bit (x.together k i terminal)+bit (x.truck k i terminal) else 0
  let endD := fliesIn d x.toPlan k terminal
  let penalty := x.returnLate s k
  0 ≤ penalty ∧ x.droneTime s k terminal-d.latest-d.bigM*(1-endD) ≤ penalty ∧
    x.truckTime s k terminal-d.latest-d.bigM*(1-endT) ≤ penalty
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := fun d => (∀ i ∈ d.eligible, cust i) ∧ 0 < d.airSpeed ∧ 0 ≤ d.bigM ∧
    (∀ s i j, arc i j → 0 < d.speed s i j) ∧ d.service depot=0 ∧
    d.earlyCost < d.lateCost ∧ ∀ k, d.lateCost < d.returnCost k
  feasible := fun d x => routing d x.toPlan ∧ (∀ k, resources d x k) ∧ (∀ s k i j, arc i j → timing d x s k i j) ∧
    (∀ s i, serviceTime d x s i) ∧ ∀ s k, endDay d x s k
  observe := fun _ x => x.toPlan
  value := fun d x => d.roadCost*(∑ k, ∑ i, ∑ j, d.road i j*(bit (x.together k i j)+bit (x.truck k i j))) +
    d.airCost*((∑ k, ∑ i, ∑ j, bit (x.drone k i j)*flyTime d i j) + ∑ k, ∑ i ∈ d.eligible, d.airService i*bit (x.servedByDrone k i)) +
    (∑ k, d.fixedCost*bit (x.deploy k)) + ((∑ s, ((∑ i : Node p, if i ≠ depot ∧ i ≠ terminal then
      d.earlyCost*x.early s i+d.lateCost*x.late s i else 0) + ∑ k, d.returnCost k*x.returnLate s k))/(p.extraScenarios+1 : Nat))
  sense := .min

end
end WholeReference
