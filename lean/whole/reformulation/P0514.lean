namespace Distribution
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  support : ∀ s f, d.almostSure s f ↔ ∀ w, f w
  finite : ∀ s (n : Nat) (f : Fin n → p.Omega → ℝ),
    d.expect s (fun w => ∑ i, f i w) = ∑ i, d.expect s (f i)
  add : ∀ s (f g : p.Omega → ℝ),
    d.expect s (fun w => f w + g w) = d.expect s f + d.expect s g
  scale : ∀ s (c : ℝ) (f : p.Omega → ℝ),
    d.expect s (fun w => c * f w) = c * d.expect s f

theorem feas (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold,WholeReference.model,submitted,L.support]
  constructor
  · intro h
    exact ⟨fun w => (h w).1,fun w t => ((h w).2.2 t).1,
      fun w t i => (((h w).2.2 t).2 i).2,fun w => ⟨fun t i => (((h w).2.2 t).2 i).1,(h w).2.1⟩⟩
  · rintro ⟨init,step,sales,cap⟩ w
    exact ⟨init w,(cap w).2,fun t => ⟨step w t,fun i => ⟨(cap w).1 t i,sales w t i⟩⟩⟩

theorem val (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted]
  rw [add_comm]
  congr 1
  rw [L.finite]
  apply Finset.sum_congr rfl
  intro t _
  rw [L.finite]
  apply Finset.sum_congr rfl
  intro i _
  simp only [L.add,L.scale]
end Distribution

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Distribution.Laws d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (Distribution.feas d h.2 x).mp hx,rfl,(Distribution.val d h.2 x).symm⟩
  · exact fun d h x hx => ⟨x, (Distribution.feas d h.2 x).mpr hx,rfl,Distribution.val d h.2 x⟩
end
#print axioms effective

