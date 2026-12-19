import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.List

/-! Capacitated single-depot routing on an undirected graph (mathematical_model.tex:6–23). -/
namespace WholeReference

abbrev Parameter := Nat  -- Number of customers.
abbrev Customer (n : Parameter) := Fin n
abbrev Vertex (n : Parameter) := Option (Customer n)  -- none is the depot.

structure Input (n : Parameter) where
  fleet : Nat
  capacity : ℝ
  demand : Customer n → ℝ
  /-- An absent cost means the edge does not exist. -/
  edge : Vertex n → Vertex n → Option ℝ

def validInput {n : Parameter} (d : Input n) : Prop :=
  0 ≤ d.capacity ∧
  (∀ i, 0 ≤ d.demand i ∧ d.demand i ≤ d.capacity) ∧
  (∀ u v, d.edge u v = d.edge v u) ∧
  ∀ u v c, d.edge u v = some c → 0 ≤ c

/-- Each route stores just the internal customers. Depot demand is zero and
the trip begins and ends at the depot by construction (TeX:9–12,16–17). -/
abbrev Route (n : Parameter) := List (Customer n)
abbrev Plan (n : Parameter) := Multiset (Route n)
abbrev Value (_ : Parameter) := ℝ

def followsEdges {n : Parameter} (d : Input n) (u : Vertex n) : Route n → Prop
  | [] => (d.edge u none).isSome = true
  | i :: rest => (d.edge u (some i)).isSome = true ∧ followsEdges d (some i) rest

noncomputable def routeCost {n : Parameter} (d : Input n) (u : Vertex n) : Route n → ℝ
  | [] => (d.edge u none).getD 0
  | i :: rest => (d.edge u (some i)).getD 0 + routeCost d (some i) rest

/-- Nonempty elementary routes on actual edges, capacity, exact partition
and available fleet bound (TeX:16–23). Numbering the used routes is private. -/
def feasible {n : Parameter} (d : Input n) (routes : List (Route n)) : Prop :=
  routes.length ≤ d.fleet ∧
  (∀ r ∈ routes, r ≠ [] ∧ r.Nodup ∧ followsEdges d none r ∧ (r.map d.demand).sum ≤ d.capacity) ∧
  ∀ i : Customer n, routes.join.count i = 1

/-- TeX:15. Each adjacent traversal is charged in every used route. -/
noncomputable def model (n : Parameter) : ModelJudge.Model (Input n) (Plan n) (Value n) where
  Raw := fun _ => List (Route n)
  sense := .min
  accepts := validInput
  feasible := feasible
  observe := fun _ routes => (routes : Multiset (Route n))
  value := fun d routes => (routes.map (routeCost d none)).sum

end WholeReference
