import WholeReference

noncomputable section
open WholeReference
theorem allUpperBounds {p} (d : Input p) (x : Plan p) (r s : ℝ)
    (h : (model p).feasible d (x,r)) (hrs : r ≤ s) :
    (model p).feasible d (x,s) ∧ (model p).value d (x,s) = s :=
  ⟨⟨h.1,fun c => le_trans (h.2 c) hrs⟩,rfl⟩
theorem leastIsOriginal {p} (d : Input p) (x : Plan p) (hC : Nonempty p.Curve)
    (h : ∃ r, upper d x r) :
    IsLeast {r | upper d x r} ((directModel p).value d x) := by
  let f := fun c => 1 - revenue d x c / d.benchmark c
  obtain ⟨r,hr⟩ := h
  have hb : BddAbove (Set.range f) := ⟨r,by rintro _ ⟨c,rfl⟩; exact hr c⟩
  change IsLeast {r | upper d x r} (sSup (Set.range f))
  exact ⟨fun c => le_csSup hb ⟨c,rfl⟩,fun y hy =>
    csSup_le (Set.range_nonempty f) (by rintro _ ⟨c,rfl⟩; exact hy c)⟩
#print axioms allUpperBounds
#print axioms leastIsOriginal
end
