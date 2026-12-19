import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  customers : Nat
  flexible : Nat
  drones : Nat
  middleStops : Nat

abbrev Customer (p : Parameter) := Fin p.customers
abbrev Node (p : Parameter) := Fin (p.customers+p.flexible+2)
abbrev Pos (p : Parameter) := Fin (p.middleStops+2)
abbrev Interval (p : Parameter) := Fin (p.middleStops+1)
abbrev Drone (p : Parameter) := Fin p.drones
structure Input (p : Parameter) where
  customerNode : Customer p → Node p
  depot : Node p
  terminal : Node p
  truckOnly : Customer p → Bool
  roadTime : Node p → Node p → ℝ
  droneTime : Node p → Customer p → Node p → Drone p → ℝ
  endurance : Node p → Customer p → Node p → Drone p → ℝ
  truckService : Customer p → ℝ
  droneService : Customer p → ℝ
  launch : Node p → ℝ
  recover : Node p → ℝ
  bigM : ℝ

structure Plan (p : Parameter) where
  atNode : Pos p → Node p
  fly : Customer p → Drone p → Pos p → Bool
  precedes : Customer p → Customer p → Pos p → Bool
  truckArrival : Pos p → ℝ
  truckDeparture : Pos p → ℝ
  droneArrival : Customer p → ℝ
  droneDeparture : Customer p → ℝ
  serviceStart : Customer p → ℝ
  serviceEnd : Customer p → ℝ
  completion : ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def atPlace {p : Parameter} (x : Plan p) (i : Node p) (s : Pos p) : ℝ := if x.atNode s = i then 1 else 0
def jobs {p : Parameter} (x : Plan p) (i : Customer p) (s : Pos p) : ℝ := ∑ u, bit (x.fly i u s)
def visits {p : Parameter} (x : Plan p) (i : Node p) : ℝ := ∑ s, atPlace x i s

def intervalOk {p : Parameter} (d : Input p) (x : Plan p) (s : Interval p) : Prop :=
  let a := s.castSucc
  let b := s.succ
  let M := d.bigM
  (x.atNode a = d.terminal → x.atNode b = d.terminal) ∧
  (∀ i j, x.truckDeparture a + d.roadTime i j - M*(2-atPlace x i a-atPlace x j b) ≤ x.truckArrival b) ∧
  (∀ i, x.droneArrival i + d.recover (x.atNode b) - M*(1-jobs x i a) ≤ x.truckDeparture b ∧
    x.serviceEnd i - M*(1-atPlace x (d.customerNode i) b) ≤ x.truckDeparture b ∧
    x.truckArrival b - M*(1-jobs x i a) ≤ x.droneArrival i) ∧
  (∀ i j u, x.droneArrival i + d.recover (x.atNode a) + d.launch (x.atNode a) -
    M*(2-bit (x.fly i u a)-bit (x.fly j u b)) ≤ x.droneDeparture j) ∧
  (∀ i k j, let slack := M*(3-jobs x j a-atPlace x i a-atPlace x k b)
            x.droneDeparture j + (∑ u, d.droneTime i j k u * bit (x.fly j u a)) +
              d.droneService j - slack ≤ x.droneArrival j ∧
            x.droneArrival j - x.droneDeparture j ≤ (∑ u, d.endurance i j k u * bit (x.fly j u a)) + slack)

def orderAt {p : Parameter} (d : Input p) (x : Plan p) (s : Pos p) (i j : Customer p) : Prop :=
  let directed := bit (x.precedes j i s)
  let M := d.bigM
  let H := d.launch (x.atNode s)
  let G := d.recover (x.atNode s)
  let yi := atPlace x (d.customerNode i) s
  let yj := atPlace x (d.customerNode j) s
  let xi := jobs x i s
  let xj := jobs x j s
  x.droneDeparture j + H - M*(3-directed-xi-xj) ≤ x.droneDeparture i ∧
  x.droneDeparture j - M*(3-directed-yi-xj) ≤ x.serviceStart i ∧
  x.serviceEnd j + H - M*(3-directed-xi-yj) ≤ x.droneDeparture i ∧
  (if s.val = 0 then (j < i → xi+xj-1 ≤ directed + bit (x.precedes i j s))
   else
    let prev : Pos p := ⟨s.val-1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
    let pi := jobs x i prev
    let pj := jobs x j prev
    (j < i → xi+xj+pi+pj+yi+yj-1 ≤ directed+bit (x.precedes i j s)) ∧
    x.droneArrival j + G - M*(3-directed-pi-pj) ≤ x.droneArrival i ∧
    x.droneDeparture i - M*(2+directed-pj-xi) ≤ x.droneArrival j ∧
    x.droneArrival j + G + H - M*(3-directed-pj-xi) ≤ x.droneDeparture i ∧
    x.serviceEnd j - M*(3-directed-pi-yj) ≤ x.droneArrival i ∧
    x.droneArrival j + G - M*(3-directed-pj-yi) ≤ x.serviceStart i)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  let last : Pos p := Fin.last (p.middleStops+1)
  let before : Pos p := (Fin.last p.middleStops).castSucc
  x.atNode 0 = d.depot ∧ x.atNode last = d.terminal ∧ x.truckArrival 0 = 0 ∧
  (∀ n, n ≠ d.terminal → visits x n ≤ 1) ∧ 0 ≤ x.completion ∧ x.truckArrival last ≤ x.completion ∧
  (∀ i, x.droneArrival i + d.recover d.terminal * jobs x i before ≤ x.completion ∧
    (∀ u, x.fly i u last = false) ∧
    (d.truckOnly i = true → ∀ u s, x.fly i u s = false) ∧
    (∑ s, jobs x i s) + visits x (d.customerNode i) = 1) ∧
  (∀ u s, (∑ i, bit (x.fly i u s)) ≤ 1) ∧ (∀ s, intervalOk d x s) ∧
  (∀ s, 0 ≤ x.truckArrival s ∧ x.truckArrival s ≤ x.truckDeparture s) ∧
  (∀ i, 0 ≤ x.droneArrival i ∧ 0 ≤ x.droneDeparture i ∧ 0 ≤ x.serviceStart i ∧ 0 ≤ x.serviceEnd i ∧
    x.serviceStart i + d.truckService i - d.bigM*(1-visits x (d.customerNode i)) ≤ x.serviceEnd i ∧
    x.serviceStart i ≤ d.bigM * visits x (d.customerNode i) ∧ x.serviceEnd i ≤ d.bigM * visits x (d.customerNode i) ∧
    ∀ s, x.droneDeparture i - d.bigM*(1-jobs x i s) ≤ x.truckDeparture s ∧
      x.truckArrival s + d.launch (x.atNode s) - d.bigM*(1-jobs x i s) ≤ x.droneDeparture i ∧
      x.truckArrival s - d.bigM*(1-atPlace x (d.customerNode i) s) ≤ x.serviceStart i) ∧
  (∀ s i j, orderAt d x s i j)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => d.depot ≠ d.terminal ∧ Function.Injective d.customerNode ∧
    ∀ i, d.customerNode i ≠ d.depot ∧ d.customerNode i ≠ d.terminal
  feasible := feasible
  observe := fun _ x => x
  value := fun _ x => x.completion
  sense := .min

end
end WholeReference
