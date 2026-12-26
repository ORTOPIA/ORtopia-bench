import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  robots : Nat
  pickers : Nat
  shelves : Nat
  orders : Nat
  products : Nat

abbrev Robot (p : Parameter) := Fin p.robots
abbrev Picker (p : Parameter) := Fin p.pickers
abbrev Shelf (p : Parameter) := Fin p.shelves
abbrev Product (p : Parameter) := Fin p.products
abbrev Order (p : Parameter) := Fin p.orders
abbrev Node (n : Nat) := Fin (n+2)
def actual {n : Nat} (i : Fin n) : Node n := i.castSucc.castSucc
def first (n : Nat) : Node n := (Fin.last n).castSucc
def last (n : Nat) : Node n := Fin.last (n+1)
structure Path (n : Nat) where
  arc : Node n → Node n → Bool
  order : Node n → Nat
structure Input (p : Parameter) where
  maxOrders : Nat
  demand : Order p → Product p → ℝ
  stock : Shelf p → Product p → ℝ
  weight : Product p → ℝ
  volume : Product p → ℝ
  weightMax : ℝ
  volumeMax : ℝ
  robotWalk : Robot p → Shelf p → Node p.shelves → ℝ
  pickerWalk : Picker p → Shelf p → Node p.shelves → ℝ
  firstRobotWalk : Robot p → Node p.shelves → ℝ
  firstPickerWalk : Picker p → Node p.shelves → ℝ
  handling : ℝ
  pathM : ℝ
  serviceOrderM : ℝ
  robotWalkM : Robot p → Shelf p → Node p.shelves → ℝ
  pickerWalkM : Picker p → Shelf p → Node p.shelves → ℝ
  startM : Shelf p → ℝ
  serviceM : Shelf p → Robot p → Robot p → ℝ
  interchangeableRobots : Robot p → Robot p → Bool
  interchangeablePickers : Picker p → Picker p → Bool
structure Plan (p : Parameter) where
  assignment : Order p → Robot p
  robotVisits : Robot p → Shelf p → Bool
  pickerVisits : Picker p → Shelf p → Bool
  quantity : Robot p → Shelf p → Product p → ℝ
  item : Robot p → Shelf p → Product p → Bool
  robotPath : Robot p → Path p.shelves
  pickerPath : Picker p → Path p.shelves
  queue : Shelf p → Path p.robots
  robotArrival : Robot p → Node p.shelves → ℝ
  pickerArrival : Picker p → Node p.shelves → ℝ
  pickStart : Robot p → Shelf p → ℝ

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def pathOk {n : Nat} (r : Path n) (visit : Fin n → Bool) (bigM : ℝ) : Prop :=
  r.order (first n) = 0 ∧ (∑ j, bit (r.arc (first n) j)) = 1 ∧ (∑ i, bit (r.arc i (last n))) = 1 ∧
  (∀ i, r.arc i i = false ∧ r.arc i (first n) = false ∧ r.arc (last n) i = false) ∧
  (∀ i : Fin n, (∑ j, bit (r.arc (actual i) j)) = bit (visit i) ∧
    (∑ j, bit (r.arc j (actual i))) = bit (visit i) ∧ (r.order (actual i) : ℝ) ≤ ∑ j, bit (visit j)) ∧
  (∀ a b, a ≠ b → a ≠ last n → b ≠ first n →
    (r.order a : ℝ)+1-bigM*(1-bit (r.arc a b)) ≤ r.order b)

def duration {p : Parameter} (d : Input p) (x : Plan p) (r : Robot p) (s : Shelf p) :=
  d.handling * ∑ u, bit (x.item r s u)
def assignmentOk {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ r, (∑ i, if x.assignment i = r then (1 : Nat) else 0) ≤ d.maxOrders) ∧
  (∀ s, (∑ a, bit (x.pickerVisits a s)) ≤ 1 ∧
    (∑ a, bit (x.pickerVisits a s)) ≤ (∑ r, bit (x.robotVisits r s)) ∧
    ∀ r, bit (x.robotVisits r s) ≤ (∑ a, bit (x.pickerVisits a s))) ∧
  (∀ r s, bit (x.robotVisits r s) ≤ (∑ u, bit (x.item r s u)) ∧ ∀ u,
    bit (x.item r s u) ≤ x.quantity r s u ∧ x.quantity r s u ≤ d.stock s u * bit (x.item r s u) ∧
    x.quantity r s u ≤ d.stock s u * bit (x.robotVisits r s)) ∧
  (∀ r u, (∑ i, if x.assignment i = r then d.demand i u else 0) = (∑ s, x.quantity r s u)) ∧
  (∀ s u, (∑ r, x.quantity r s u) ≤ d.stock s u) ∧
  (∀ r, (∑ s, ∑ u, d.weight u * x.quantity r s u) ≤ d.weightMax ∧
    (∑ s, ∑ u, d.volume u * x.quantity r s u) ≤ d.volumeMax) ∧
  (∀ a b, a < b → d.interchangeablePickers a b = true →
    (∑ s : Shelf p, (s.val+1 : ℝ)*bit (x.pickerVisits a s)) ≤ ∑ s : Shelf p, (s.val+1 : ℝ)*bit (x.pickerVisits b s)) ∧
  (∀ a b, a < b → d.interchangeableRobots a b = true →
    (∑ i : Order p, if x.assignment i = a then i.val+1 else 0) ≤ ∑ i : Order p, if x.assignment i = b then i.val+1 else 0)

def timing {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ r j, 0 ≤ x.robotArrival r j ∧ (j ≠ first p.shelves →
    d.firstRobotWalk r j * bit ((x.robotPath r).arc (first p.shelves) j) ≤ x.robotArrival r j)) ∧
  (∀ a j, 0 ≤ x.pickerArrival a j ∧ (j ≠ first p.shelves →
    d.firstPickerWalk a j * bit ((x.pickerPath a).arc (first p.shelves) j) ≤ x.pickerArrival a j)) ∧
  (∀ r s, 0 ≤ x.pickStart r s ∧ x.pickStart r s ≤ d.startM s * bit (x.robotVisits r s) ∧
    x.robotArrival r (actual s) ≤ d.startM s * bit (x.robotVisits r s)) ∧
  (∀ a s, x.pickerArrival a (actual s) ≤ d.startM s * bit (x.pickerVisits a s)) ∧
  (∀ r s j, j ≠ first p.shelves → j ≠ actual s →
    x.pickStart r s + duration d x r s + d.robotWalk r s j -
      d.robotWalkM r s j*(1-bit ((x.robotPath r).arc (actual s) j)) ≤ x.robotArrival r j ∧
    ∀ a, x.pickStart r s + duration d x r s + d.pickerWalk a s j -
      d.pickerWalkM a s j*(1-bit ((x.pickerPath a).arc (actual s) j)) ≤ x.pickerArrival a j) ∧
  (∀ r s a, max (x.robotArrival r (actual s)) (x.pickerArrival a (actual s)) -
    d.startM s*(2-bit (x.robotVisits r s)-bit (x.pickerVisits a s)) ≤ x.pickStart r s) ∧
  (∀ r q s, r ≠ q → x.pickStart r s + duration d x r s -
    d.serviceM s r q*(1-bit ((x.queue s).arc (actual r) (actual q))) ≤ x.pickStart q s)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p × ℝ
  accepts := fun d => 0 < p.robots ∧ 0 ≤ d.pathM ∧ 0 ≤ d.serviceOrderM ∧
    (∀ s r q, r ≠ q → 0 ≤ d.serviceM s r q) ∧
    (∀ r s j, j ≠ WholeReference.first p.shelves → j ≠ WholeReference.actual s → 0 ≤ d.robotWalkM r s j) ∧
    (∀ a s j, j ≠ WholeReference.first p.shelves → j ≠ WholeReference.actual s → 0 ≤ d.pickerWalkM a s j)
  feasible := fun d y => let x := y.1
                         assignmentOk d x ∧ timing d x ∧
                           (∀ r, pathOk (x.robotPath r) (x.robotVisits r) d.pathM) ∧
                           (∀ a, pathOk (x.pickerPath a) (x.pickerVisits a) d.pathM) ∧
                           (∀ s, pathOk (x.queue s) (fun r => x.robotVisits r s) d.serviceOrderM) ∧
                           (∀ r, x.robotArrival r (last p.shelves) ≤ y.2) ∧
                           ∃ r, x.robotArrival r (last p.shelves) = y.2
  observe := fun _ y => y.1
  value := fun _ y => y.2
  sense := .min

end
end WholeReference
