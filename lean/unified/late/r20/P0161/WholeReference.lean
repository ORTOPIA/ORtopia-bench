import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  aircraft : Nat
  nodes : Nat
  requests : Nat
  inputSlots : Nat
  horizon : Nat

abbrev Plane (p : Parameter) := Fin p.aircraft
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Group (p : Parameter) := Fin p.requests
abbrev Slot (p : Parameter) := Fin p.inputSlots
abbrev Time (p : Parameter) := Fin (p.horizon+1)
structure Input (p : Parameter) where
  base : Plane p → Node p
  allowedArc : Node p → Node p → Bool
  flightTime : Node p → Node p → Nat
  minFlight : Nat
  turnaround : Nat
  energy : Node p → Node p → ℝ
  cost : Node p → Node p → ℝ
  charger : Node p → Bool
  minBattery : Plane p → ℝ
  maxBattery : Plane p → ℝ
  chargeRate : Plane p → ℝ
  seats : Plane p → Nat
  parkingCapacity : Node p → Nat
  flightCapacity : Node p → Node p → Nat
  origin : Group p → Node p
  destination : Group p → Node p
  requestTime : Group p → Nat
  latest : Group p → Nat
  maxWait : Group p → Nat
  passengers : Group p → Nat
  allowTransfer : Group p → Node p → Bool
  fare : Group p → ℝ
  rejection : Group p → ℝ

structure Flight (p : Parameter) where
  fromNode : Node p
  toNode : Node p
  depart : Time p
structure Ticket (p : Parameter) where
  plane : Plane p
  first : Slot p
  twoLeg : Bool
structure Plan (p : Parameter) where
  flight : Plane p → Slot p → Option (Flight p)
  arrival : Plane p → Slot p → Nat
  remaining : Plane p → Slot p → ℝ
  charge : Plane p → Slot p → ℝ
  ticket : Group p → Option (Ticket p)

abbrev Value (_ : Parameter) := ℝ

def previous {p : Parameter} {α : Type} (values : Slot p → α) (initial : α) (m : Slot p) : α :=
  if m.val = 0 then initial else values ⟨m.val-1, lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩

-- A path of at most the remaining duration expresses the bound on the
-- shortest return. No fictitious finite duration is assigned to an absent path.
inductive Returns {p : Parameter} (d : Input p) (base : Node p) : Node p → Nat → Prop where
  | here : Returns d base base 0
  | step {i j : Node p} {t : Nat} : d.allowedArc i j = true → Returns d base j t →
      Returns d base i (d.flightTime i j + t)
def slotOk {p : Parameter} (d : Input p) (x : Plan p) (n : Plane p) (m : Slot p) : Prop :=
  let t0 := previous (x.arrival n) 0 m
  let b0 := previous (x.remaining n) (d.maxBattery n) m
  let q := x.charge n m
  (d.minBattery n) ≤ x.remaining n m ∧ x.remaining n m ≤ (d.maxBattery n) ∧
  0 ≤ q ∧ b0+q ≤ (d.maxBattery n) ∧ x.arrival n m ≤ p.horizon ∧
  match x.flight n m with
  | none => q = 0 ∧ x.remaining n m = b0 ∧ x.arrival n m = t0 ∧ m.val ≠ 0
  | some f =>
    let duration := d.flightTime f.fromNode f.toNode
    d.allowedArc f.fromNode f.toNode = true ∧
    (f.fromNode = d.base n → ∃ t, Returns d (d.base n) f.toNode t ∧ f.depart.val + duration + t ≤ p.horizon) ∧
    f.fromNode ≠ f.toNode ∧ m.val < p.horizon/(d.turnaround+d.minFlight) ∧
    (m.val+1)*d.turnaround + m.val*d.minFlight ≤ f.depart.val ∧
    x.arrival n m = f.depart.val + duration ∧ t0 + d.turnaround ≤ f.depart.val ∧
    x.remaining n m = b0 + q - d.energy f.fromNode f.toNode ∧ q ≤ (d.maxBattery n) ∧
    (if m.val = 0 then f.fromNode = d.base n ∧ q = 0 else
      (∃ prev : Flight p, previous (x.flight n) none m = some prev ∧ prev.toNode = f.fromNode) ∧
      q ≤ (d.chargeRate n) * (1/10 : ℝ) * (f.depart.val-t0 : ℝ) ∧ (d.charger f.fromNode = false → q = 0)) ∧
    (f.toNode ≠ d.base n → ∃ j : Slot p, j.val = m.val+1 ∧ (x.flight n j).isSome = true)

def ticketOk {p : Parameter} (d : Input p) (x : Plan p) (g : Group p) (z : Ticket p) : Prop :=
  ∃ f : Flight p, x.flight z.plane z.first = some f ∧ f.fromNode = d.origin g ∧
    previous (x.arrival z.plane) 0 z.first ≤ d.requestTime g ∧
    d.requestTime g ≤ f.depart.val ∧ f.depart.val ≤ min (d.latest g) (d.requestTime g + d.maxWait g) ∧
    (if z.twoLeg then d.allowTransfer g f.toNode = true ∧ f.toNode ≠ d.origin g ∧ f.toNode ≠ d.destination g ∧
      ∃ (j : Slot p) (second : Flight p), j.val = z.first.val+1 ∧ x.flight z.plane j = some second ∧
        second.fromNode = f.toNode ∧ second.toNode = d.destination g ∧
        second.depart.val = x.arrival z.plane z.first + d.turnaround
     else f.toNode = d.destination g)

def carries {p : Parameter} (x : Plan p) (n : Plane p) (m : Slot p) (g : Group p) : Bool :=
  match x.ticket g with
  | none => false
  | some z => decide (z.plane = n ∧ (m = z.first ∨ (z.twoLeg = true ∧ m.val = z.first.val+1)))

def parked {p : Parameter} (d : Input p) (x : Plan p) (n : Plane p) (i : Node p) (t : Time p) : ℤ :=
  (if d.base n = i then 1 else 0) + ∑ m, match x.flight n m with
    | none => 0
    | some f => (if f.toNode = i ∧ x.arrival n m < t.val then 1 else 0) -
        (if f.fromNode = i ∧ f.depart.val < t.val then 1 else 0)

def airborne {p : Parameter} (x : Plan p) (n : Plane p) (m : Slot p) (i j : Node p) (t : Time p) : Nat :=
  match x.flight n m with
  | none => 0
  | some f => if f.fromNode = i ∧ f.toNode = j ∧ f.depart.val < t.val ∧ t.val ≤ x.arrival n m then 1 else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ n : Plane p, ∃ m : Slot p, m.val = 0 ∧ (x.flight n m).isSome = true) ∧
  (∀ n m, slotOk d x n m) ∧ (∀ g z, x.ticket g = some z → ticketOk d x g z) ∧
  (∀ n m, (∑ g, if carries x n m g then 1 else 0 : Nat) ≤ 2 ∧
    (∑ g, if carries x n m g then d.passengers g else 0) ≤ (d.seats n)) ∧
  (∀ i j t, (∑ n, ∑ m, airborne x n m i j t) ≤ d.flightCapacity i j) ∧
  (∀ n i t, 0 ≤ parked d x n i t ∧ parked d x n i t ≤ 1) ∧
  (∀ i t, (∑ n, parked d x n i t) ≤ (d.parkingCapacity i : ℤ))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    (∀ n, 0 ≤ d.minBattery n ∧ d.minBattery n ≤ d.maxBattery n ∧ 0 ≤ d.chargeRate n) ∧
    0 < d.minFlight ∧
    (∀ i j, d.allowedArc i j = true → i ≠ j ∧ d.minFlight ≤ d.flightTime i j) ∧
    ((∃ i j, d.allowedArc i j = true ∧ d.minFlight = d.flightTime i j) ∨
      ((∀ i j, d.allowedArc i j = false) ∧ d.minFlight = 1))
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ g, if (x.ticket g).isSome then d.fare g else -d.rejection g) -
    ∑ n, ∑ m, match x.flight n m with
      | some f => d.cost f.fromNode f.toNode
      | none => 0
  sense := .max

end
end WholeReference
