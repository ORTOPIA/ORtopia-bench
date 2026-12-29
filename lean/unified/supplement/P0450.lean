import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace StockProof
open WholeReference
open scoped BigOperators
variable {p : Parameter}

theorem splitValue (x : Plan p) (t : Period p) (i : Leg p) :
    WholeReference.next (fun u => x.marginal u i) t =
    (if h : t.val + 1 < p.extraPeriods + 1 then x.marginal ⟨t.val+1,h⟩ else fun _ => 0) i := by
  unfold WholeReference.next
  split <;> rfl

theorem rows_iff (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · intro hx
    have lift (t : Period p) (a : Leg p → ℤ)
        (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (d.capacity i : ℤ))
        (S : Offer p) (hs : ∀ j ∈ S, ∀ i, (d.consumption i j : ℤ) ≤ a i) :=
      hx t (fun i => (a i).toNat) S
        (fun i => by dsimp only; apply Int.ofNat_le.mp; rw [Int.toNat_of_nonneg (ha i).1]; exact (ha i).2)
        (fun j hj i => by dsimp only; apply Int.ofNat_le.mp; rw [Int.toNat_of_nonneg (ha i).1]; exact hs j hj i)
    refine ⟨?_,?_,?_⟩
    · intro t a ha S hs
      have h := lift t a ha S hs
      have cn (i) : ((a i).toNat : ℝ) = (a i : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (ha i).1]
      simpa only [Finset.sum_sub_distrib,sub_add_sub_comm,cn,splitValue] using h
    · intro t a ha
      have h := lift t a ha ∅ (by simp)
      have cn (i) : ((a i).toNat : ℝ) = (a i : ℝ) := by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg (ha i).1]
      simpa only [Finset.sum_sub_distrib,sub_add_sub_comm,cn,splitValue,
        Finset.sum_empty,sub_zero,ge_iff_le,sub_nonneg] using h
    · simp
  · intro hx t a S ha hs
    have h := hx.1 t (fun i => (a i : ℤ))
      (fun i => ⟨Int.natCast_nonneg _,by dsimp only; exact_mod_cast ha i⟩) S
      (fun j hj i => by dsimp only; exact_mod_cast hs j hj i)
    simpa only [Finset.sum_sub_distrib,sub_add_sub_comm,Int.cast_natCast,splitValue] using h

end StockProof
open StockProof
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d _ plan v
  constructor
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(rows_iff d x).mp hx,hp,hv⟩
  · rintro ⟨x,hx,hp,hv⟩
    exact ⟨x,(rows_iff d x).mpr hx,hp,hv⟩
#print axioms verified
