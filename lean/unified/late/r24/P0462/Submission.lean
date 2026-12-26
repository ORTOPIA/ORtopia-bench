import WholeReference
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real
open AllocationVariants
open scoped BigOperators
noncomputable section
open Classical
def boundsOK {n : Nat} (d : Input n) (r : Route n) (i : Nat) (q : ℝ) (m : Nat) : Prop :=
  (d.offers r i q m).Nonempty ∧ ∀ a ∈ d.offers r i q m, a ≤ min q (m:ℝ) ∧ q-a ∈ d.states r (i+1)
structure Evaluation (n : Nat) where
  selected : Plan n
  v : Route n → Nat → ℝ → ℝ
  H : Route n → Nat → ℝ → Nat → ℝ
def submitted (n : Nat) : ModelJudge.Model (Input n) (Plan n) ℝ where
  Raw := fun _ => Evaluation n
  accepts := fun d => accepts d ∧
    (∃ D : Finset Nat, ∃ w : Nat → Nat, D.Nonempty ∧ (∀ i ∈ D, 0 < w i) ∧
      ∀ i, d.mass i = if i ∈ D then (w i : ℝ) / (∑ j in D, (w j : ℝ)) else 0) ∧
    ∀ r : Route n, r ≠ [] → r.Nodup → d.capacity ∈ d.states r 1 ∧
      ∀ i, 0 < i → i < r.length → ∀ q ∈ d.states r i, ∀ k, 0 < d.mass k → boundsOK d r i q (k+1)
  feasible := fun d x =>
    (∀ r : Route n, r ≠ [] → r.Nodup →
      (∀ q ∈ d.states r r.length, x.v r r.length q =
        ∑' k : Nat, d.mass k * (min q (k+1:Nat) / (k+1:Nat))) ∧
      ∀ i, 0 < i → i < r.length → ∀ q ∈ d.states r i,
        (∀ k, 0 < d.mass k →
          IsGreatest (Set.image (fun a : ℝ => min (a / (k+1:Nat)) (x.v r (i+1) (q-a)))
             (d.offers r i q (k+1))) (x.H r i q (k+1))) ∧
        Summable (fun k : Nat => |d.mass k * x.H r i q (k+1)|) ∧
        x.v r i q = ∑' k : Nat, d.mass k * x.H r i q (k+1)) ∧
    (∀ r ∈ x.selected, r ≠ [] ∧ r.Nodup ∧ d.target ≤ x.v r 1 d.capacity) ∧
    ∀ j : Customer n, (x.selected.filter fun r => j ∈ r).card = 1
  observe := fun _ x => x.selected
  value := fun d x => ∑ r in x.selected, travel d none r
  sense := .min
end
