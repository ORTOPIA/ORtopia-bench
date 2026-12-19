import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
structure Parameter where
  customers : Nat
  lockers : Nat
abbrev Customer (p : Parameter) := Fin p.customers
abbrev Locker (p : Parameter) := Fin p.lockers
abbrev Point := ℝ × ℝ
abbrev Place := Option Point
abbrev Allocation (p : Parameter) := Customer p → Point
structure Input (p : Parameter) where
  home : Customer p → Point
  radius : Customer p → ℝ
  siteRadius : Point → ℝ
  window : Customer p → ℝ × ℝ
  park : Point → ℝ × ℝ
  service : Point → ℝ
  quantity : Point → ℝ
  fleet : Nat
  capacity : ℝ
  speed : ℝ
  fixedCost : Locker p → ℝ
  distance : Place → Place → ℝ
  rate : Place → Place → ℝ
  weights : Fin 3 → ℝ

def squared (a b : Point) := (a.1 - b.1)^2 + (a.2 - b.2)^2
def sites {p : Parameter} (a : Allocation p) : Finset Point := by
  classical exact Finset.univ.image a
def scatter {p : Parameter} (d : Input p) (a : Allocation p) : ℝ := ∑ j, squared (d.home j) (a j)

def assignment {p : Parameter} (d : Input p) (a : Allocation p) : Prop := by
  classical exact
    (∀ j, squared (d.home j) (a j) ≤ (d.radius j)^2 ∧ d.radius j ≤ d.siteRadius (a j) ∧
      ∀ c ∈ sites a, squared (d.home j) (a j) ≤ squared (d.home j) c) ∧
    ∀ c ∈ sites a,
      let block := Finset.univ.filter (fun j => a j = c)
      (block.card : ℝ) * c.1 = ∑ j ∈ block, (d.home j).1 ∧
      (block.card : ℝ) * c.2 = ∑ j ∈ block, (d.home j).2

def selected {p : Parameter} (d : Input p) (a : Allocation p) : Prop :=
  assignment d a ∧ ∀ b, assignment d b →
    (sites a).card ≤ (sites b).card ∧ ((sites a).card = (sites b).card → scatter d a ≤ scatter d b)

-- On the supplied family the full parking interval is inside all associated
-- customer windows and spans exactly one service duration. Quantity is data.
def oneTask {p : Parameter} (d : Input p) (a : Allocation p) : Prop :=
  ∀ j, let c := a j
       (d.window j).1 ≤ (d.park c).1 ∧ (d.park c).2 ≤ (d.window j).2 ∧
       (d.park c).2 - (d.park c).1 = d.service c ∧ 0 < d.service c ∧ 0 ≤ d.quantity c

structure Route where
  visits : List (Place × ℝ)
  finish : ℝ
structure Plan (p : Parameter) where
  locations : Allocation p
  routes : Locker p → Option Route
abbrev Value (_ : Parameter) := ℝ

def walk {p : Parameter} (d : Input p) (available : Finset Point) (finish : ℝ)
    (prev : Place) (ready load : ℝ) : List (Place × ℝ) → Prop
  | [] => prev.isSome ∧ ready + d.distance prev none / d.speed ≤ finish
  | (dest,t) :: rest =>
    ready + d.distance prev dest / d.speed ≤ t ∧
    match dest with
    | none => prev.isSome ∧ walk d available finish none t 0 rest
    | some c => c ∈ available ∧ load + d.quantity c ≤ d.capacity ∧
                walk d available finish dest (t + d.service c) (load + d.quantity c) rest

def visitCount (c : Point) (r : Option Route) : Nat := by
  classical exact match r with
    | none => 0
    | some route => (route.visits.filter (fun v => decide (v.1 = some c))).length

def travel {p : Parameter} (d : Input p) (prev : Place) : List (Place × ℝ) → ℝ
  | [] => d.distance prev none * d.rate prev none
  | (dest,_) :: rest => d.distance prev dest * d.rate prev dest + travel d dest rest

def deviation {p : Parameter} (d : Input p) : List (Place × ℝ) → ℝ
  | [] => 0
  | (none,_) :: rest => deviation d rest
  | (some c,t) :: rest => max ((d.park c).1 - t) 0 + max (t - (d.park c).2) 0 + deviation d rest

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    0 < d.speed ∧ 0 ≤ d.capacity ∧ (∀ j, 0 ≤ d.radius j) ∧
    (∀ u v, 0 ≤ d.distance u v) ∧ ∀ a, selected d a → oneTask d a
  feasible := fun d x => selected d x.locations ∧
    (∑ k, if (x.routes k).isSome then 1 else 0) ≤ d.fleet ∧
    (∀ k r, x.routes k = some r → walk d (sites x.locations) r.finish none 0 0 r.visits) ∧
    ∀ c ∈ sites x.locations, ∑ k, visitCount c (x.routes k) = 1
  observe := fun _ x => x
  value := fun d x => ∑ k, match x.routes k with
    | none => 0
    | some r => d.weights 0 * d.fixedCost k + d.weights 1 * travel d none r.visits +
                d.weights 2 * deviation d r.visits
  sense := .min
end
end WholeReference
