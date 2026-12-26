import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trains : Nat
  resources : Nat
  extraLegs : Fin trains → Nat

abbrev Train (p : Parameter) := Fin p.trains
abbrev Seg (p : Parameter) := Fin p.resources
abbrev Leg (p : Parameter) (k : Train p) := Fin (p.extraLegs k+1)
abbrev Boundary (p : Parameter) (k : Train p) := Fin (p.extraLegs k+2)
structure Input (p : Parameter) where
  path : (k : Train p) → Leg p k → Seg p
  duration : (k : Train p) → Leg p k → Nat
  moving : Seg p → Bool
  through : Train p → Bool
  length : Seg p → ℝ
  speedLimit : (k : Train p) → Leg p k → ℝ
  accelerationMax : (k : Train p) → Leg p k → ℝ
  brakeMax : (k : Train p) → Leg p k → ℝ
  emergencyBrake : (k : Train p) → Leg p k → ℝ
  safety : ℝ
  minHeadway : ℝ
  maxHeadway : ℝ
  bigM : ℝ
  -- Physical conflict pairs in Q take track identity, adjacency and block type into account.
  horizon : Nat
  origin : Train p → Nat
  adjacent : Seg p → Seg p → Bool
  checkPair : (i j : Train p) → Leg p i → Leg p j → Seg p → Bool

structure Plan (p : Parameter) where
  enter : (k : Train p) → Boundary p k → Nat
  speed : (k : Train p) → Boundary p k → ℝ
  cruiseStart : (k : Train p) → Leg p k → Nat
  cruiseEnd : (k : Train p) → Leg p k → Nat
  cruiseSpeed : (k : Train p) → Leg p k → ℝ
  acceleration : (k : Train p) → Leg p k → ℝ
  braking : (k : Train p) → Leg p k → ℝ
  leads : Train p → Train p → Seg p → Bool
  first : Train p → Train p → Bool
  next : Train p → Train p → Bool

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def startSeg {p : Parameter} (d : Input p) (k : Train p) := d.path k 0
def uses {p : Parameter} (d : Input p) (k : Train p) (s : Seg p) : Prop := ∃ e, d.path k e = s

def trajectory {p : Parameter} (d : Input p) (x : Plan p) (k : Train p) (e : Leg p k) : Prop :=
  let v := x.speed k e.castSucc
  let w := x.cruiseSpeed k e
  let u := x.speed k e.succ
  let ta := x.enter k e.castSucc
  let tb := x.cruiseStart k e
  let tc := x.cruiseEnd k e
  let td := x.enter k e.succ
  0 ≤ v ∧ v ≤ d.speedLimit k e ∧ 0 ≤ w ∧ w ≤ d.speedLimit k e ∧
  0 ≤ x.acceleration k e ∧ x.acceleration k e ≤ d.accelerationMax k e ∧
  -d.brakeMax k e ≤ x.braking k e ∧ x.braking k e ≤ 0 ∧
  td ≤ d.horizon ∧ td = ta + d.duration k e ∧ ta ≤ tb ∧ tb ≤ tc ∧ tc ≤ td ∧
  w = v+x.acceleration k e*(tb-ta : ℝ) ∧ u = w+x.braking k e*(td-tc : ℝ) ∧
  d.length (d.path k e) = (v+w)/2*(tb-ta : ℝ) + w*(tc-tb : ℝ) + (w+u)/2*(td-tc : ℝ)

def ordering {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i j s, x.leads i j s = true → i ≠ j ∧ uses d i s ∧ uses d j s) ∧
  (∀ i j s, i ≠ j → uses d i s → uses d j s → bit (x.leads i j s)+bit (x.leads j i s) = 1) ∧
  (∀ (i j : Train p) (a : Leg p i) (b : Leg p j), i < j → d.path i a = d.path j b → d.moving (d.path i a) = false →
    let l := bit (x.leads i j (d.path i a))
    (x.enter j b.castSucc : ℝ)+d.duration j b+d.safety-l*d.bigM ≤ x.enter i a.castSucc ∧
    (x.enter i a.castSucc : ℝ)+d.duration i a+d.safety-(1-l)*d.bigM ≤ x.enter j b.castSucc) ∧
  (∀ i j, x.first i j = true → i ≠ j ∧ d.origin i = d.origin j) ∧
  (∀ i j, i ≠ j → d.origin i = d.origin j →
    bit (x.first i j) + bit (x.first j i) = 1 ∧
    (startSeg d i = startSeg d j → x.first i j = x.leads i j (startSeg d i)) ∧
    (x.next i j = true ↔ x.enter i 0 < x.enter j 0 ∧
      ¬ ∃ r, d.origin r = d.origin i ∧ x.enter i 0 < x.enter r 0 ∧ x.enter r 0 < x.enter j 0)) ∧
  (∀ i j, x.next i j = true → i ≠ j ∧ d.origin i = d.origin j ∧ x.first i j = true) ∧
  (∀ i, (∑ j, bit (x.next i j)) ≤ 1 ∧ (∑ j, bit (x.next j i)) ≤ 1) ∧
  (∀ i, let s := d.origin i
        (∑ k, ∑ j, if d.origin k = s then bit (x.next k j) else 0) =
          (∑ k, if d.origin k = s then (1 : ℝ) else 0) - 1) ∧
  (∀ i j, i ≠ j → d.origin i = d.origin j →
    let l := bit (x.first i j)
    let a : ℝ := x.enter i 0
    let b : ℝ := x.enter j 0
    b+d.minHeadway-l*d.bigM ≤ a ∧ a+d.minHeadway-(1-l)*d.bigM ≤ b ∧
    a ≤ b+d.maxHeadway+l*d.bigM+(1-bit (x.next j i))*d.bigM ∧
    b ≤ a+d.maxHeadway+(1-l)*d.bigM+(1-bit (x.next i j))*d.bigM) ∧
  (∀ i, let count := (∑ j, bit (x.next i j)*bit (d.through j)) +
          ∑ j, ∑ h, if i ≠ h ∧ j ≠ h ∧ i ≠ j then bit (x.next i j)*bit (x.next j h)*bit (d.through h) else 0
        if d.through i then count ≤ 1 else count = (∑ j, bit (x.next i j)))

def brakingSafe {p : Parameter} (d : Input p) (x : Plan p) (i j : Train p) (a : Leg p i) (b : Leg p j) (orderSeg : Seg p) : Prop :=
  let exit := x.enter i a.succ
  let beginTime := x.enter j b.castSucc
  let endTime := x.enter j b.succ
  let check : ℝ := if beginTime ≤ exit then 1 else 0
  let inside : ℝ := if exit ≤ endTime then 1 else 0
  let active := check*inside*bit (x.leads i j orderSeg)
  let u := x.speed j b.castSucc
  let v := x.cruiseSpeed j b
  let w := x.speed j b.succ
  let bound := fun (s t : Bool) => max u (max v w) / d.emergencyBrake j b + d.safety -
    (3-bit s-bit t-active)*d.bigM ≤ (endTime-exit : ℝ)
  bound (decide (u ≤ v)) (decide (v ≤ w)) ∧ bound (decide (v ≤ u)) (decide (w ≤ v)) ∧
  bound (decide (u = v)) (decide (v = w)) ∧ bound (decide (u ≤ v)) (decide (v = w)) ∧
  bound (decide (u = v)) (decide (w ≤ v)) ∧ bound (decide (u ≤ v)) (decide (w ≤ v))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    0 < d.minHeadway ∧ d.minHeadway ≤ d.maxHeadway ∧ 0 ≤ d.safety ∧ 0 < d.bigM ∧
    (∀ k, Function.Injective (d.path k) ∧ (∑ e, d.duration k e) ≤ d.horizon) ∧
    (∀ k e, 0 < d.emergencyBrake k e ∧ 0 ≤ d.accelerationMax k e ∧
      0 ≤ d.brakeMax k e ∧ 0 < d.speedLimit k e ∧ 0 < d.duration k e) ∧
    (∀ s, 0 < d.length s) ∧
    (∀ r s, d.adjacent r s = true → d.moving r = false ∧ d.moving s = false) ∧
    ∀ i j a b s, d.checkPair i j a b s = true → i ≠ j ∧ uses d i s ∧ uses d j s ∧
      ((d.path i a = d.path j b ∧ d.moving (d.path i a) = true) ∨ d.adjacent (d.path i a) (d.path j b) = true)
  feasible := fun d x => ordering d x ∧ (∀ k, x.speed k 0 = 0 ∧ x.speed k (Fin.last (p.extraLegs k+1)) = 0) ∧
    (∀ k e, trajectory d x k e) ∧ ∀ i j a b s, d.checkPair i j a b s = true → brakingSafe d x i j a b s
  observe := fun _ x => x
  value := fun _ x => ∑ k, (x.enter k (Fin.last (p.extraLegs k+1)) : ℝ)
  sense := .min

end
end WholeReference
