import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  vehicles : Nat
  copies : Nat
  startDepots : Nat
  endDepots : Nat
  pricePeriods : Nat
abbrev R (p : Parameter) := Fin p.requests
abbrev K (p : Parameter) := Fin p.vehicles
abbrev C (p : Parameter) := Fin p.copies
abbrev M (p : Parameter) := Fin p.pricePeriods
abbrev N (p : Parameter) := Sum (R p × Bool) (Sum (C p) (Sum (Fin p.startDepots) (Fin p.endDepots)))
private def pick {p : Parameter} (r : R p) : N p := .inl (r,false)
private def dropOff {p : Parameter} (r : R p) : N p := .inl (r,true)
private def station {p : Parameter} (c : C p) : N p := .inr (.inl c)
private def isPassenger {p : Parameter} : N p → Bool | .inl _ => true | _ => false
private def isPickup {p : Parameter} : N p → Bool | .inl (_,b) => !b | _ => false
private def isDrop {p : Parameter} : N p → Bool | .inl (_,b) => b | _ => false
private def isStation {p : Parameter} : N p → Bool | .inr (.inl _) => true | _ => false
private def isStart {p : Parameter} : N p → Bool | .inr (.inr (.inl _)) => true | _ => false
private def isEnd {p : Parameter} : N p → Bool | .inr (.inr (.inr _)) => true | _ => false
structure Input (p : Parameter) where
  fromDepot : K p → Fin p.startDepots
  toDepot : K p → Fin p.endDepots
  physicalStation : C p → Nat
  distance : N p → N p → ℝ
  transit : N p → N p → ℝ
  consumption : N p → N p → ℝ
  loadChange : N p → ℝ
  early : N p → ℝ
  late : N p → ℝ
  service : N p → ℝ
  direct : R p → ℝ
  rideLimit : R p → ℝ
  priceBoundary : Fin (p.pricePeriods+1) → ℝ
  slope : M p → ℝ
  intercept : M p → ℝ
  distanceRate : ℝ
  rideRate : R p → ℝ
  chargeRate : ℝ
  capacity : ℝ
  batteryCapacity : ℝ
  initialBattery : K p → ℝ
  reserve : K p → ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  drive : N p → N p → K p → Bool
  time : N p → K p → ℝ
  load : N p → K p → ℝ
  battery : N p → K p → ℝ
  excessRide : R p → ℝ
  charging : C p → K p → Bool → ℝ
  period : C p → K p → Bool → M p → Bool
  contribution : C p → K p → Bool → M p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def origin {p : Parameter} (d : Input p) (k : K p) : N p := .inr (.inr (.inl (d.fromDepot k)))
private def dest {p : Parameter} (d : Input p) (k : K p) : N p := .inr (.inr (.inr (d.toDepot k)))
private def flow {p : Parameter} (x : Plan p) (i j : N p) (k : K p) := bit (x.drive i j k)
private def inbound {p : Parameter} (x : Plan p) (j : N p) (k : K p) (allow : N p → Bool) :=
  ∑ i : N p, if allow i then flow x i j k else 0
private def outbound {p : Parameter} (x : Plan p) (i : N p) (k : K p) (allow : N p → Bool) :=
  ∑ j : N p, if allow j then flow x i j k else 0
private def radius (x center m : ℝ) : Prop := center-m ≤ x ∧ x ≤ center+m
private def routing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, x.drive i i k = false) ∧
  (∀ i k, (isPassenger i || isStation i) = true → (∑ j, flow x i j k) = ∑ j, flow x j i k) ∧
  (∀ r, (∑ k, inbound x (pick r) k (fun i => !isEnd i)) = 1 ∧
        (∑ k, inbound x (dropOff r) k isPassenger) = 1) ∧
  (∀ c k, inbound x (station c) k (fun i => isDrop i || isStation i || isStart i) ≤ 1) ∧
  (∀ k, let ent := inbound x (dest d k) k (fun i => isDrop i || isStation i || decide (i = origin d k))
        let ext := outbound x (origin d k) k (fun j => isPickup j || isStation j || decide (j = dest d k))
        ent ≤ 1 ∧ ext ≤ 1 ∧ ent = ext) ∧
  (∀ r k, outbound x (pick r) k isPassenger = inbound x (dropOff r) k
     (fun i => isPassenger i && decide (i ≠ pick r ∧ i ≠ dropOff r))) ∧
  (∀ i j k, ((isStart j || isEnd j) = true ∧ j ≠ dest d k) ∨
    ((isStart i || isEnd i) = true ∧ i ≠ origin d k) → x.drive i j k = false) ∧
  (∀ c e k, d.physicalStation c = d.physicalStation e → x.drive (station c) (station e) k = false)
private def timing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, 0 ≤ x.time i k ∧ d.early i ≤ x.time i k ∧ x.time i k ≤ d.late i) ∧
  (∀ r, 0 ≤ x.excessRide r ∧ ∀ k, let a := pick r; let b := dropOff r
    x.time a k+d.service a+d.direct r ≤ x.time b k ∧
    x.time b k+d.service b-x.time a k-d.service a ≤ d.rideLimit r ∧
    x.time b k-x.time a k-d.service a-d.direct r ≤ x.excessRide r) ∧
  (∀ i j k, i ≠ j → x.time i k+d.transit i j+d.service i-d.bigM*(1-flow x i j k) ≤ x.time j k)
private def charges {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∀ c k, let i := station c
         let start := x.charging c k false
         let finish := x.charging c k true
         x.time i k+d.service i ≤ start ∧ start ≤ finish ∧
         0 ≤ (∑ m, (x.contribution c k true m - x.contribution c k false m)) ∧
         (∀ j, i ≠ j → (isPickup j || isEnd j || isStation j) = true →
           finish ≤ x.time j k-d.transit i j+d.bigM*(1-flow x i j k)) ∧
         ∀ edge, let time := x.charging c k edge
                 0 ≤ time ∧ (∑ m, bit (x.period c k edge m)) = inbound x i k (fun j => !isEnd j) ∧
                 ∀ m, let activePeriod := bit (x.period c k edge m)
                      let slack := d.bigM*(1-activePeriod)
                      let lower := d.priceBoundary m.castSucc
                      let upper := d.priceBoundary m.succ
                      let fee := x.contribution c k edge m
                      lower-slack ≤ time ∧ time ≤ upper+slack ∧
                      radius fee (d.slope m*time+d.intercept m) slack ∧ radius fee 0 (d.bigM*activePeriod) ∧
                      0 ≤ fee ∧ fee ≤ d.slope m*upper + d.intercept m
private def resources {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i k, 0 ≤ x.load i k ∧ x.load i k ≤ d.capacity ∧
    (isPassenger i = false → x.load i k = 0) ∧ 0 ≤ x.battery i k) ∧
  (∀ k, d.reserve k ≤ x.battery (dest d k) k ∧ x.battery (origin d k) k = d.initialBattery k) ∧
  (∀ i j k, i ≠ j → isStart j = false →
    let m := d.bigM*(1-flow x i j k)
    (isEnd i = false → radius (x.load j k) (x.load i k + d.loadChange i) m) ∧
    (isStation i = false → radius (x.battery j k) (x.battery i k-d.consumption i j) m)) ∧
  (∀ c k, let i := station c
          let charge := d.chargeRate*(x.charging c k true-x.charging c k false)
          x.battery i k + charge ≤ d.batteryCapacity ∧
          ∀ j, j ≠ i → isStart j = false → isDrop j = false →
            radius (x.battery j k) (x.battery i k - d.consumption i j + charge) (d.bigM*(1-flow x i j k)))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.bigM ∧ 0 ≤ d.capacity ∧ 0 ≤ d.chargeRate ∧ (∀ i, d.distance i i = 0) ∧
    (∀ m : M p, d.priceBoundary m.castSucc ≤ d.priceBoundary m.succ) ∧
    (∀ m n : M p, m.val+1 = n.val →
      d.slope m*d.priceBoundary m.succ + d.intercept m = d.slope n*d.priceBoundary n.castSucc + d.intercept n)
  feasible := fun d x => routing d x ∧ timing d x ∧ charges d x ∧ resources d x
  observe := fun _ x => x
  value := fun d x => (∑ k, ∑ c, ∑ m, (x.contribution c k true m-x.contribution c k false m)) +
    d.distanceRate*(∑ k, ∑ i, ∑ j, d.distance i j*flow x i j k) + (∑ r, d.rideRate r*x.excessRide r)
  sense := .min
end
end WholeReference
