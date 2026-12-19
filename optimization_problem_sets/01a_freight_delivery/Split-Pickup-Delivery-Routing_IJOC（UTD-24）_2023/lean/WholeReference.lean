import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! P0051. EC.2a–p in mathematical_model.tex; the final network-convention
paragraph includes flow conservation, travel time and cost at both depot copies.
Nodes 0 and 1 are the start and dummy end depots; nodes 2 onward are customers.
The public plan records arcs and signed handling quantities. Load levels are
feasibility witnesses with the one-sided propagation required by EC.2g–h. -/
namespace WholeReference
open scoped BigOperators
noncomputable section

structure Parameter where
  customers : Nat
  vehicles : Nat

abbrev Node (p : Parameter) := Fin (p.customers + 2)
abbrev Vehicle (p : Parameter) := Fin p.vehicles
def start (p : Parameter) : Node p := ⟨0, by omega⟩
def finish (p : Parameter) : Node p := ⟨1, by omega⟩

structure Input (p : Parameter) where
  isPickup : Node p → Bool
  quantity : Node p → ℝ
  travelCost : Node p → Node p → ℝ
  travelTime : Node p → Node p → ℝ
  capacity : ℝ
  durationLimit : ℝ

structure Plan (p : Parameter) where
  usesArc : Vehicle p → Node p → Node p → Bool
  handled : Vehicle p → Node p → ℝ

structure Decision (p : Parameter) where
  plan : Plan p
  load : Vehicle p → Node p → ℝ

abbrev Value (_p : Parameter) := ℝ

def active {p : Parameter} (x : Plan p) (k : Vehicle p) (i j : Node p) : Bool :=
  decide (i ≠ j) && x.usesArc k i j

def edge {p : Parameter} (x : Plan p) (k : Vehicle p) (i j : Node p) : ℝ :=
  if active x k i j then 1 else 0

def outFlow {p : Parameter} (x : Plan p) (k : Vehicle p) (i : Node p) : ℝ :=
  ∑ j, edge x k i j

def inFlow {p : Parameter} (x : Plan p) (k : Vehicle p) (j : Node p) : ℝ :=
  ∑ i, edge x k i j

def legal {p : Parameter} (d : Input p) : Prop :=
  d.quantity (start p) = 0 ∧ d.quantity (finish p) = 0 ∧
  ∀ i : Node p, 2 ≤ i.val → if d.isPickup i then 0 ≤ d.quantity i else d.quantity i ≤ 0

def feasible {p : Parameter} (d : Input p) (x : Decision p) : Prop :=
  (∀ k, outFlow x.plan k (start p) = inFlow x.plan k (finish p)) ∧
  (∀ k i, outFlow x.plan k i = inFlow x.plan k i) ∧
  (∀ i, (∑ k, x.plan.handled k i) = d.quantity i) ∧
  (∀ k (i : Node p), 2 ≤ i.val →
    if d.isPickup i then
      0 ≤ x.plan.handled k i ∧ x.plan.handled k i ≤ min (d.quantity i) d.capacity * outFlow x.plan k i
    else
      x.plan.handled k i ≤ 0 ∧ max (d.quantity i) (-d.capacity) * outFlow x.plan k i ≤ x.plan.handled k i) ∧
  (∀ k (i j : Node p), i ≠ j → 2 ≤ j.val →
    if d.isPickup j then
      x.load k i + x.plan.handled k j + (edge x.plan k i j - 1) * (d.capacity + 1) ≤ x.load k j
    else
      x.load k j ≤ x.load k i + x.plan.handled k j + (1 - edge x.plan k i j) * (d.capacity + 1)) ∧
  (∀ k i, 0 ≤ x.load k i ∧ x.load k i ≤ d.capacity) ∧
  (∀ k, (∑ i, ∑ j, d.travelTime i j * edge x.plan k i j) ≤ d.durationLimit) ∧
  (∀ k (s : Finset (Node p)), (∀ i ∈ s, 2 ≤ i.val) → 1 < s.card →
    (∑ i ∈ s, ∑ j ∈ s, edge x.plan k i j) ≤ (s.card : ℝ) - 1) ∧
  (∀ k, x.plan.handled k (start p) = 0 ∧ x.plan.handled k (finish p) = 0)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Decision p
  accepts := legal
  feasible := feasible
  observe := fun _ x => ⟨active x.plan, x.plan.handled⟩
  value := fun d x => ∑ k, ∑ i, ∑ j, d.travelCost i j * edge x.plan k i j
  sense := .min

end
end WholeReference
