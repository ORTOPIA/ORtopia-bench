import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  nodes : Nat
  materials : Nat
  vehicles : Nat

abbrev Node (p : Parameter) := Fin p.nodes
abbrev Material (p : Parameter) := Fin p.materials
abbrev Vehicle (p : Parameter) := Fin p.vehicles
structure Input (p : Parameter) where
  arc : Node p → Node p → Bool
  affected : Finset (Node p)
  sources : Finset (Node p)
  hospitals : Finset (Node p)
  distance : Node p → Node p → ℝ
  need : Material p → Node p → ℝ
  casualties : Node p → ℝ
  hospitalLimit : Node p → ℝ
  supply : Material p → ℝ
  freightCapacity : Vehicle p → ℝ
  patientCapacity : Vehicle p → ℝ
  departures : Vehicle p → ℝ

structure Plan (p : Parameter) where
  delivered : Material p → Node p → Node p → ℝ
  evacuated : Node p → Node p → Nat
  unmet : Material p → Node p → ℝ
  unserved : Node p → ℝ
  allocatedStock : Material p → Node p → ℝ
  traversals : Vehicle p → Node p → Node p → Nat

abbrev Value (_ : Parameter) := ℝ

def netGoods {p : Parameter} (x : Plan p) (a : Material p) (o : Node p) : ℝ :=
  (∑ j, x.delivered a j o) - ∑ j, x.delivered a o j
def netPatients {p : Parameter} (x : Plan p) (o : Node p) : ℝ :=
  (∑ j, (x.evacuated j o : ℝ)) - ∑ j, (x.evacuated o j : ℝ)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ a i j, 0 ≤ x.delivered a i j) ∧
  (∀ i j, d.arc i j = false → x.evacuated i j = 0 ∧
    (∀ a, x.delivered a i j = 0) ∧ (∀ v, x.traversals v i j = 0)) ∧
  (∀ a i, 0 ≤ x.unmet a i ∧ (i ∉ d.affected → x.unmet a i = 0) ∧
    0 ≤ x.allocatedStock a i ∧ (i ∉ d.sources → x.allocatedStock a i = 0)) ∧
  (∀ i, 0 ≤ x.unserved i ∧ (i ∉ d.affected → x.unserved i = 0)) ∧
  (∀ i ∈ d.affected, (∀ a, netGoods x a i + x.unmet a i = d.need a i) ∧
    -netPatients x i + x.unserved i = d.casualties i) ∧
  (∀ i ∈ d.sources, ∀ a, -netGoods x a i ≤ x.allocatedStock a i) ∧
  (∀ i ∈ d.hospitals, netPatients x i ≤ d.hospitalLimit i) ∧
  (∀ a, (∑ i ∈ d.affected, x.unmet a i) = max ((∑ i ∈ d.affected, d.need a i)-d.supply a) 0 ∧
    (∑ i ∈ d.sources, x.allocatedStock a i) ≤ d.supply a) ∧
  (∑ i ∈ d.affected, x.unserved i) = max ((∑ i ∈ d.affected, d.casualties i) -
    (∑ i ∈ d.hospitals, d.hospitalLimit i)) 0 ∧
  (∀ i j, d.arc i j = true → (∑ a, x.delivered a i j) ≤
    (∑ v, d.freightCapacity v * x.traversals v i j) ∧
    (x.evacuated i j : ℝ) ≤ ∑ v, d.patientCapacity v * x.traversals v i j) ∧
  (∀ v i, i ∈ d.affected → (∑ j, x.traversals v i j) = ∑ j, x.traversals v j i) ∧
  (∀ v, (∑ i ∈ d.sources ∪ d.hospitals, ∑ j, (x.traversals v i j : ℝ)) ≤ d.departures v)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, d.arc i i = false
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ v, ∑ i, ∑ j, d.distance i j * x.traversals v i j
  sense := .min

end
end WholeReference
