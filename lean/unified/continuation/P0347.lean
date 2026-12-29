import Predicates
import WholeReference
import PlanGraph

open WholeReference
open scoped BigOperators

set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace ParcelEquivalence

private theorem bit_binary (b : Bool) :
    bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp [bit]

private theorem bit_zero_iff (b : Bool) :
    bit b = 0 ↔ b = false := by
  cases b <;> simp [bit]

private theorem bit_one_iff (b : Bool) :
    bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

private theorem zone_rule {p : Parameter} (d : Input p) (x : Plan p) :
    sub5 p d x ↔ gold3 p d x := by
  constructor
  · intro h i z r hz
    have he : (if d.home i = z then (1 : ℝ) else 0) = 0 :=
      if_neg (Ne.symm hz)
    exact (bit_zero_iff (x.deliver i z r)).mp (h i z r (Or.inl he))
  · intro h i z r hg
    have hz : z ≠ d.home i := by
      intro heq
      rcases hg with he | hn
      · have ht : (if d.home i = z then (1 : ℝ) else 0) = 1 :=
          if_pos heq.symm
        exact one_ne_zero (ht.symm.trans he)
      · exact hn rfl
    exact (bit_zero_iff (x.deliver i z r)).mpr (h i z r hz)

-- Off-home deliveries vanish, so the full zone sum reduces to the home zone.
private theorem zone_sum {p : Parameter} (d : Input p) (x : Plan p)
    (h : gold3 p d x) (i : Parcel p) :
    (∑ z : Zone p, ∑ r : Robot p z, bit (x.deliver i z r)) =
      ∑ r : Robot p (d.home i), bit (x.deliver i (d.home i) r) := by
  refine Finset.sum_eq_single (d.home i) ?_ ?_
  · intro z _ hz
    refine Finset.sum_eq_zero ?_
    intro r _
    exact (bit_zero_iff (x.deliver i z r)).mpr (h i z r hz)
  · intro hn
    exact False.elim (hn (Finset.mem_univ (d.home i)))

private theorem capacity_sum {p : Parameter} (d : Input p) (x : Plan p)
    (h : gold3 p d x) (z : Zone p) (r : Robot p z) :
    (∑ i : Parcel p, if d.home i = z then bit (x.deliver i z r) else 0) =
      ∑ i : Parcel p, bit (x.deliver i z r) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hi : d.home i = z
  · exact if_pos hi
  · rw [if_neg hi]
    exact ((bit_zero_iff (x.deliver i z r)).mpr
      (h i z r (Ne.symm hi))).symm

private theorem to_submitted {p : Parameter} (d : Input p) (x : Plan p)
    (hx : feasible d x) : actual_constraint p d x := by
  rcases (cover_constraint p d x).mp hx with
    ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine ⟨fun i => bit_binary (x.truck i),
    fun i z r => bit_binary (x.deliver i z r),
    fun z r => bit_binary (x.enabled z r),
    ⟨⟨x.trucks, rfl⟩, h0⟩,
    ?_, (zone_rule d x).mpr h3,
    fun _ _ hn => False.elim (hn rfl),
    ?_, ?_, fun i j z r => h6 z r i j, h5⟩
  · intro i
    change bit (x.truck i) +
      (∑ z : Zone p, ∑ r : Robot p z, bit (x.deliver i z r)) = 1
    rw [zone_sum d x h3 i]
    exact h1 i (d.home i) rfl
  · intro i hi
    exact (bit_one_iff (x.truck i)).mpr (h2 i hi)
  · intro z r
    have hc := h4 z r
    rw [capacity_sum d x h3 z r] at hc
    exact hc

private theorem to_reference {p : Parameter} (d : Input p) (x : Plan p)
    (hx : actual_constraint p d x) : feasible d x := by
  rcases hx with ⟨_, _, _, ⟨_, h0⟩, ha, hz, _, ho, hc, hd, ht⟩
  have h3 : gold3 p d x := (zone_rule d x).mp hz
  apply (cover_constraint p d x).mpr
  refine ⟨h0, ?_, ?_, h3, ?_, ht, fun z r i j => hd i j z r⟩
  · intro i z he
    subst z
    have hs : bit (x.truck i) +
        (∑ z : Zone p, ∑ r : Robot p z, bit (x.deliver i z r)) = 1 :=
      ha i
    rw [zone_sum d x h3 i] at hs
    exact hs
  · intro i hi
    exact (bit_one_iff (x.truck i)).mp (ho i hi)
  · intro z r
    rw [capacity_sum d x h3 z r]
    exact hc z r

-- Both objectives charge the same four terms with different parentheses.
private theorem cost_eq {p : Parameter} (d : Input p) (x : Plan p) :
    cost d x = actual_objective p d x := by
  unfold cost actual_objective sub11 bit
  exact add_assoc _ _ _

end ParcelEquivalence

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x, ParcelEquivalence.to_submitted d x hx, rfl,
      (ParcelEquivalence.cost_eq d x).symm⟩
  · intro d _ x hx
    exact ⟨x, ParcelEquivalence.to_reference d x hx, rfl,
      ParcelEquivalence.cost_eq d x⟩

#print axioms verified
