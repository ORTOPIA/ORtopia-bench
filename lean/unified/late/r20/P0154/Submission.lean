import InputContract
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open WholeReference
namespace Manuscript
-- Actual boundary speeds and times are shared by successive legs.
def leg {p : GParam} (d : GInput p) (x : GPlan p) (k : Train p) (s : Leg p k) :=
  let t := x.enter k s.castSucc
  let e := x.enter k s.succ
  let b := x.cruiseStart k s
  let c := x.cruiseEnd k s
  let v := x.speed k s.castSucc
  let u := x.cruiseSpeed k s
  let w := x.speed k s.succ
  e = t + d.duration k s ∧ t ≤ b ∧ b ≤ c ∧ c ≤ e ∧ e ≤ d.horizon ∧
  0 ≤ v ∧ v ≤ d.speedLimit k s ∧ 0 ≤ u ∧ u ≤ d.speedLimit k s ∧
  0 ≤ x.acceleration k s ∧ x.acceleration k s ≤ d.accelerationMax k s ∧
  -d.brakeMax k s ≤ x.braking k s ∧ x.braking k s ≤ 0 ∧
  u = v + x.acceleration k s*(b-t : ℝ) ∧ w = u + x.braking k s*(e-c : ℝ) ∧
  d.length (d.path k s) = (v+u)/2*(b-t : ℝ) + u*(c-b : ℝ) + (u+w)/2*(e-c : ℝ)

def sequenceOk {p : GParam} (d : GInput p) (x : GPlan p) :=
  (∀ i j s, x.leads i j s = true → i ≠ j ∧ uses d i s ∧ uses d j s) ∧
  (∀ i j s, i ≠ j → uses d i s → uses d j s → bit (x.leads j i s) = 1-bit (x.leads i j s)) ∧
  (∀ i j a b, i < j → d.path i a = d.path j b → d.moving (d.path i a) = false →
    let l := bit (x.leads i j (d.path i a))
    (x.enter i a.castSucc : ℝ) ≥ x.enter j b.succ + d.safety-d.bigM*l ∧
    (x.enter j b.castSucc : ℝ) ≥ x.enter i a.succ + d.safety-d.bigM*(1-l)) ∧
  (∀ i j, (x.first i j = true ∨ x.next i j = true) → i ≠ j ∧ d.origin i = d.origin j) ∧
  (∀ i j, i ≠ j → d.origin i = d.origin j →
    let y := fun k => (x.enter k 0 : ℝ)
    let f := bit (x.first i j)
    bit (x.first j i) = 1-f ∧
    (d.path i 0 = d.path j 0 → x.first i j = x.leads i j (d.path i 0)) ∧
    d.minHeadway-d.bigM*f ≤ y i-y j ∧
    y i-y j ≤ d.maxHeadway+d.bigM*f+d.bigM*(1-bit (x.next j i)) ∧
    bit (x.next i j) ≤ f ∧
    (x.next i j = true ↔ y i < y j ∧ ¬∃ k, d.origin k = d.origin i ∧ y i < y k ∧ y k < y j)) ∧
  (∀ i, (∑ j, bit (x.next i j)) ≤ 1 ∧ (∑ j, bit (x.next j i)) ≤ 1 ∧
    (∑ j, ∑ k, if d.origin j = d.origin i then bit (x.next j k) else 0) =
     (∑ j, if d.origin j = d.origin i then (1 : ℝ) else 0) - 1) ∧
  (∀ i, let count := ∑ j, (bit (x.next i j)*bit (d.through j) +
          ∑ k, if i ≠ k ∧ j ≠ k ∧ i ≠ j then bit (x.next i j)*bit (x.next j k)*bit (d.through k) else 0)
        if d.through i then count ≤ 1 else count = (∑ j, bit (x.next i j)))

def check {p : GParam} (d : GInput p) (x : GPlan p) (i j : Train p) (r : Leg p i) (s : Leg p j) (a : Seg p) :=
  let front := x.enter i r.succ
  let back := x.enter j s.succ
  let overlap := bit (decide (front ≥ x.enter j s.castSucc))*bit (decide (front ≤ back))*bit (x.leads i j a)
  let u := x.speed j s.castSucc
  let v := x.cruiseSpeed j s
  let w := x.speed j s.succ
  let pair := fun (l h : Bool) => (back-front : ℝ) ≥
    max u (max v w)/d.emergencyBrake j s + d.safety - d.bigM*(3-bit l-bit h-overlap)
  pair (decide (u ≤ v)) (decide (v ≤ w)) ∧ pair (decide (u ≥ v)) (decide (v ≥ w)) ∧
  pair (decide (u = v)) (decide (v = w)) ∧ pair (decide (u ≤ v)) (decide (v = w)) ∧
  pair (decide (u = v)) (decide (v ≥ w)) ∧ pair (decide (u ≤ v)) (decide (v ≥ w))
end Manuscript

def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => (∀ k s, Manuscript.leg d x k s) ∧
    (∀ k, x.speed k 0 = 0 ∧ x.speed k (Fin.last (p.extraLegs k+1)) = 0) ∧
    Manuscript.sequenceOk d x ∧
    (∀ i j r s u, d.checkPair i j r s u = true → Manuscript.check d x i j r s u)
  observe := fun _ x => x
  value := fun _ x => ∑ k, (x.enter k (Fin.last (p.extraLegs k+1)) : ℝ)
  sense := .min
end
