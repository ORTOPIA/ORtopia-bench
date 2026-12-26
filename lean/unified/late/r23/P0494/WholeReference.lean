import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
open Classical
structure Parameter where
  customers : Nat
  records : Nat
  dim : Nat
  lockers : Nat
abbrev Customer (p : Parameter) := Fin p.customers
abbrev Record (p : Parameter) := Fin p.records
abbrev Locker (p : Parameter) := Fin p.lockers
abbrev Point (p : Parameter) := Fin p.dim → ℝ
abbrev Window := ℝ × ℝ
abbrev Allocation (p : Parameter) := Record p → Point p
abbrev Task (p : Parameter) := Point p × Nat
abbrev Place (p : Parameter) := Option (Point p)
structure Input (p : Parameter) where
  owner : Record p → Customer p
  home : Record p → Point p
  radius : Customer p → ℝ
  serviceRadius : Locker p → ℝ
  window : Record p → Window
  park : Point p → Set ℝ
  service : Point p → ℝ
  split : (Record p → Set ℝ) → ℝ → List Window
  quantity : Task p → ℝ
  fleet : Nat
  capacity : ℝ
  speed : ℝ
  fixedCost : Locker p → ℝ
  distance : Place p → Place p → ℝ
  rate : Place p → Place p → ℝ
  weights : Fin 3 → ℝ
structure Route (p : Parameter) where
  visits : List (Option (Task p) × ℝ)
  finish : ℝ
structure Plan (p : Parameter) where
  locations : Allocation p
  routes : Locker p → Option (Route p)
abbrev Value (_ : Parameter) := ℝ
variable {p : Parameter}
def sq (x y : Point p) := ∑ i, (x i-y i)^2
def sites (a : Allocation p) : Finset (Point p) := Finset.univ.image a
def scatter (d : Input p) (a : Allocation p) := ∑ j, sq (d.home j) (a j)
def assignment (d : Input p) (a : Allocation p) :=
  (∀ j, sq (d.home j) (a j) ≤ (d.radius (d.owner j))^2 ∧
    ∀ c ∈ sites a, sq (d.home j) (a j) ≤ sq (d.home j) c) ∧
  ∀ c ∈ sites a, let group := Finset.univ.filter (fun j => a j = c)
                 ∀ i, (group.card:ℝ)*c i = ∑ j ∈ group, d.home j i
def selected (d : Input p) (a : Allocation p) :=
  assignment d a ∧ ∀ b, assignment d b →
    (sites a).card ≤ (sites b).card ∧ ((sites a).card = (sites b).card → scatter d a ≤ scatter d b)
def windows (d : Input p) (a : Allocation p) (c : Point p) :=
  d.split (fun j => if a j = c then Set.Icc (d.window j).1 (d.window j).2 ∩ d.park c else ∅) (d.service c)
def tasks (d : Input p) (a : Allocation p) :=
  (sites a).biUnion fun c => (Finset.range (windows d a c).length).image (fun i => (c,i))
def withinRadius (d : Input p) (a : Allocation p) (c : Point p) (k : Locker p) :=
  ∀ j, a j = c → d.radius (d.owner j) ≤ d.serviceRadius k
def walk (d : Input p) (a : Allocation p) (k : Locker p) (finish : ℝ)
    (prev : Place p) (ready load : ℝ) : List (Option (Task p) × ℝ) → Prop
  | [] => prev.isSome ∧ ready + d.distance prev none / d.speed ≤ finish
  | (dest,t) :: rest =>
    ready + d.distance prev (dest.map Prod.fst) / d.speed ≤ t ∧
    match dest with
    | none => prev.isSome ∧ walk d a k finish none t 0 rest
    | some u => u ∈ tasks d a ∧ withinRadius d a u.1 k ∧ load + d.quantity u ≤ d.capacity ∧
                walk d a k finish (some u.1) (t + d.service u.1) (load + d.quantity u) rest
def visitCount (u : WholeReference.Task p) (route : Option (Route p)) :=
  match route with
  | none => 0
  | some r => (r.visits.filter (fun v : Option (Task p) × ℝ => decide (v.1 = some u))).length
def travel (d : Input p) (prev : Place p) : List (Option (Task p) × ℝ) → ℝ
  | [] => d.distance prev none * d.rate prev none
  | (dest,_) :: rest =>
    let loc := dest.map Prod.fst
    d.distance prev loc * d.rate prev loc + travel d loc rest
def deviation (d : Input p) (a : Allocation p) : List (Option (Task p) × ℝ) → ℝ
  | [] => 0
  | (none,_) :: rest => deviation d a rest
  | (some u,t) :: rest =>
    let w := ((windows d a u.1).get? u.2).getD (0,0)
    max (w.1 - t) 0 + max (t - w.2) 0 + deviation d a rest
def domain (d : Input p) :=
  0 < d.speed ∧ 0 ≤ d.capacity ∧ (∀ j, 0 ≤ d.radius j) ∧
  (∀ u v, 0 ≤ d.distance u v ∧ 0 ≤ d.rate u v) ∧
  (∀ j, (d.window j).1 ≤ (d.window j).2) ∧
  (∀ k, 0 ≤ d.fixedCost k ∧ 0 ≤ d.serviceRadius k) ∧ (∀ i, 0 ≤ d.weights i) ∧
  (∀ s, d.split (fun _ => ∅) s = []) ∧
  ∀ a, selected d a → (∀ u ∈ tasks d a, 0 ≤ d.quantity u) ∧
    ∀ c ∈ sites a, 0 < d.service c ∧ ∀ w ∈ windows d a c, w.1 ≤ w.2
def runs (d : Input p) (x : Plan p) :=
  (∑ k, if (x.routes k).isSome then 1 else 0) ≤ d.fleet ∧
  (∀ k r, x.routes k = some r → walk d x.locations k r.finish none 0 0 r.visits) ∧
  ∀ u ∈ tasks d x.locations, ∑ k, visitCount u (x.routes k) = 1
def expense (d : Input p) (x : Plan p) := ∑ k, match x.routes k with
  | none => 0
  | some r => d.weights 0 * d.fixedCost k + d.weights 1 * travel d none r.visits +
              d.weights 2 * deviation d x.locations r.visits
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d x => selected d x.locations ∧ runs d x
  observe := fun _ x => x
  value := expense
  sense := .min
end
end WholeReference
