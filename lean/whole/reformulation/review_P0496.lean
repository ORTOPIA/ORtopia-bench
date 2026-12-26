open MeasureTheory
open scoped ENNReal
open WholeReference
theorem diracPiece (a : ℝ) (A : Set ℝ) : (Measure.dirac a).restrict A =
    if a ∈ A then Measure.dirac a else 0 := by
  ext S hS
  rw [Measure.restrict_apply hS]
  by_cases ha : a ∈ A
  · by_cases hs : a ∈ S <;> simp [Measure.dirac_apply,Set.indicator,ha,hs]
  · simp [Measure.dirac_apply,Set.indicator,ha]
/-- Partial result. Establish Bayes consistency on every measurable set,
pooling first-period laws, prior recovery and the type-specific no-undercut
inequality, without treating a constant objective as a profit identity. -/
theorem effective (p : GParam) (a : GInput p) (x : GPlan p)
    (h : (submitted p).feasible a x) :
    (gold p).accepts a ∧ WholeReference.consistent a x ∧
    (∀ i c, x.first i c = Measure.dirac a) ∧
    (∀ i, x.posterior i a = a) ∧
    (∀ i c, (gold p).value a x i c = WholeReference.firstReturn a x i c a) ∧
    (∀ i q, q < a → q + x.posterior i q ≤ (submitted p).value a x i false) := by
  obtain ⟨laws,bounds,_,_,_,optimal,_,pool,_⟩ := h
  have ip : 0 < a ∧ a < 1 := ⟨(pool true true).1,(pool true true).2.1⟩
  have first := fun i c => (pool i c).2.2.1
  have prior := fun i => (pool i true).2.2.2.1
  refine ⟨⟨ip.1.le,ip.2.le⟩,?_,first,prior,?_,?_⟩
  · intro i
    refine ⟨(laws i true).2.2.1,fun q => (bounds i q).1,?_⟩
    intro A hA
    rw [first (!i) true,first (!i) false,Measure.dirac_apply' _ hA,diracPiece]
    by_cases ha : a ∈ A
    · simp [ha,prior i,Set.indicator,integral_dirac]
      <;> ring
    · simp [ha,Set.indicator]
  · intro i c
    change (∫ u, firstReturn a x i c u ∂x.first i c) = firstReturn a x i c a
    rw [first i c,integral_dirac]
  · intro i q hq
    have t := optimal i false q
    simpa only [if_pos hq, Bool.false_eq_true,not_false_eq_true,if_true] using t
end
#print axioms effective
