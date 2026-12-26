open scoped BigOperators
namespace Slots
variable {p : GParam}
/-- A nonlinear choice of nonnegative density (e.g. lower right derivative).
Superadditivity is only needed as a bound on a finite simultaneous family. -/
def clock (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ s t, 0 ≤ s ∧ s ≤ t → f s ≤ f t ∧ f t - f s ≤ t - s

structure Laws (d : GInput p) (rate : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  support : ∀ a : p.Omega → Prop, d.expect (fun w => if a w then 0 else 1) = 0 ↔ ∀ w, a w
  nonnegative : ∀ f, clock f → ∀ t, 0 ≤ t → 0 ≤ rate f t
  bounded : ∀ f, clock f → ∀ t, 0 ≤ t → rate f t ≤ 1
  lower : ∀ f : Fin p.nClass → ℝ → ℝ, (∀ i, clock (f i)) → ∀ t, 0 ≤ t →
    (∑ i, rate (f i) t) ≤ rate (fun t => ∑ i, f i t) t
  primitive : ∀ f, clock f → ∀ t, 0 ≤ t → d.integrateTo t (rate f) = f t
  half : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

theorem value (d : GInput p) {r} (h : Laws d r) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  apply congrArg d.expect
  funext w
  apply h.half
  intro t ht
  simp only [if_pos ht,neg_mul,Int.cast_sub,Int.cast_sum,mul_div_assoc]

theorem feas (d : GInput p) {r} (h : Laws d r) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  have aux (f : p.Omega → Prop) (inst : DecidablePred f) :
      d.expect (fun w => @ite ℝ (f w) (inst w) 0 1) = 0 ↔ ∀ w, f w := by
    have e : inst = fun w => Classical.propDecidable (f w) := Subsingleton.elim _ _
    subst inst
    exact h.support f
  constructor
  · rintro ⟨a,_,m,q,o⟩
    refine ⟨(aux _ _).mpr ?_,o⟩
    intro w
    constructor
    · intro k
      refine ⟨fun i => (a w i k).1,?_⟩
      rintro t ht s ⟨hs,st⟩
      refine ⟨fun i => sub_nonneg.mpr ((a w i k).2 s t ⟨hs,st⟩).1,?_⟩
      rw [Finset.sum_sub_distrib]
      have b := (m w k).2 s t ⟨hs,st⟩
      linarith
    · intro i
      constructor
      · simpa only [Int.cast_sub,Int.cast_sum,Int.cast_zero] using
          congrArg (fun z : ℤ => (z : ℝ)) (q w i).1
      · intro t ht
        simpa only [Int.cast_sub,Int.cast_sum,Int.cast_zero] using
          (Int.cast_le (R := ℝ)).mpr ((q w i).2 t ht)
  · rintro ⟨e,o⟩
    have a := (aux _ _).mp e
    have inc (w : p.Omega) (k : Fin p.nServer) (s t : ℝ) (u : 0 ≤ s ∧ s ≤ t) :=
      ((a w).1 k).2 t (u.1.trans u.2) s u
    have c (w : p.Omega) (i : Fin p.nClass) (k : Fin p.nServer) :
        clock (x.allocation i k w) := by
      refine ⟨((a w).1 k).1 i,?_⟩
      intro s t u
      obtain ⟨n,b⟩ := inc w k s t u
      exact ⟨sub_nonneg.mp (n i),le_trans
        (Finset.single_le_sum (f := fun j => x.allocation j k w t - x.allocation j k w s)
          (fun j _ => n j) (Finset.mem_univ i)) b⟩
    have agg (w : p.Omega) (k : Fin p.nServer) :
        clock (fun t => ∑ i, x.allocation i k w t) := by
      refine ⟨Finset.sum_eq_zero (fun i _ => (c w i k).1),?_⟩
      intro s t u
      refine ⟨Finset.sum_le_sum (fun i _ => ((c w i k).2 s t u).1),?_⟩
      rw [← Finset.sum_sub_distrib]
      exact (inc w k s t u).2
    refine ⟨c,⟨fun i k w => r (x.allocation i k w),?_⟩,?_,?_,o⟩
    · intro w k t ht
      exact ⟨le_trans (h.lower (fun i => x.allocation i k w) (fun i => c w i k) t ht)
        (h.bounded _ (agg w k) t ht),fun i => ⟨h.nonnegative _ (c w i k) t ht,
        (h.primitive _ (c w i k) t ht).symm⟩⟩
    · intro w k
      refine ⟨sub_eq_zero.mpr (agg w k).1.symm,?_⟩
      intro s t u
      have b := ((agg w k).2 s t u).2
      linarith
    · intro w i
      constructor
      · have e0 := ((a w).2 i).1
        rw [← Int.cast_sum,← Int.cast_sub] at e0
        exact Int.cast_injective (e0.trans Int.cast_zero.symm)
      · intro t ht
        have en := ((a w).2 i).2 t ht
        rw [← Int.cast_sum,← Int.cast_sub] at en
        exact (Int.cast_le (R := ℝ)).mp (by simpa only [Int.cast_zero] using en)
end Slots

theorem effective (p : GParam) (r : (ℝ → ℝ) → ℝ → ℝ) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Slots.Laws d r} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x,(Slots.feas d h.2 x).mp hx,rfl,(Slots.value d h.2 x).symm⟩
  · exact fun d h x hx => ⟨x,(Slots.feas d h.2 x).mpr hx,rfl,Slots.value d h.2 x⟩
end
#print axioms effective
