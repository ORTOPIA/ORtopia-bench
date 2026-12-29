import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace AllocationProof
open WholeReference
open scoped BigOperators
variable {p : Parameter}

private theorem cluster (d : Input p) (g : Fin p.groups)
    (f : Fin p.regions → Fin p.kinds → ℝ) :
    (∑ i, ∑ k, if d.regionGroup i = g then f i k else 0) =
    ∑ i, if d.regionGroup i = g then (∑ k, f i k) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d.regionGroup i = g <;> simp [h]

private theorem reorder (d : Input p) (g : Fin p.groups) (f : Plan p) :
    (∑ m, ∑ k, ∑ i, if d.regionGroup i = g then f m i k else 0) =
    ∑ i, if d.regionGroup i = g then (∑ m, ∑ k, f m i k) else 0 := by
  calc
    _ = ∑ m, ∑ i, if d.regionGroup i = g then (∑ k, f m i k) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      exact cluster d g (f m)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : d.regionGroup i = g <;> simp [h]

private theorem zero_group (d : Input p) (x : Plan p) (h : feasible d x)
    (g : Fin p.groups) (hz : (∑ i, ∑ k, if d.regionGroup i = g then d.demand i k else 0) = 0) :
    (∑ m, ∑ k, ∑ i, if d.regionGroup i = g then x m i k else 0) = 0 := by
  rw [reorder d g x]
  rw [cluster d g d.demand] at hz
  apply le_antisymm
  · apply le_trans _ (le_of_eq hz)
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : d.regionGroup i = g
    · simp only [if_pos hi]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => h.2.1 i k
    · simp [hi]
  · apply Finset.sum_nonneg
    intro i _
    split
    · exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => h.1 m i k
    · exact le_rfl

theorem same_constraints (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have comm (m i k) : x m i k * d.volume k = d.volume k * x m i k := mul_comm _ _
  simp only [model,submitted,comm]
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,zero_group d x h⟩
  · rintro ⟨a,b,c,e,_⟩
    exact ⟨a,b,c,e⟩

theorem same_score (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted]
  apply Finset.sum_congr rfl
  intro g _
  let cost : Plan p := fun m i k =>
    x m i k * (d.setup m k * d.elapsed i + d.transit m i k)
  have hc := reorder d g cost
  dsimp only [cost] at hc
  rw [cluster d g d.demand, reorder d g x, hc]
  have comm (m i k) : x m i k * (d.setup m k * d.elapsed i + d.transit m i k) =
      (d.setup m k * d.elapsed i + d.transit m i k) * x m i k := mul_comm _ _
  by_cases h : 0 < (∑ i, if d.regionGroup i = g then (∑ k, d.demand i k) else 0)
  · simp only [groupScore,gt_iff_lt,h,if_true,comm,mul_div_assoc]
  · simp only [groupScore,gt_iff_lt,h,if_false]

end AllocationProof
open AllocationProof

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d _ plan v
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(same_constraints d x).mp hx,hp,(same_score d x).symm.trans hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(same_constraints d x).mpr hx,hp,(same_score d x).trans hv⟩
#print axioms verified
