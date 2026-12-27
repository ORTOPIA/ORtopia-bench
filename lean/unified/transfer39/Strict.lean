namespace Transfer39
theorem incompatible :
    ¬ ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d → ∀ v : ℝ,
      ((∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x ≤ v) ↔
        ∃ y, (submitted p).feasible d y ∧ (submitted p).value d y ≤ v) := by
  intro shared
  obtain ⟨p,d,hd,_,_,lo,hi,hlt,⟨x,hx,hv⟩,bound⟩ := ortopiaTransfer
  have other := shared p d hd lo
  first
  | obtain ⟨y,hy,le⟩ := other.mp ⟨x,hx,hv.le⟩
    exact (not_le_of_gt hlt) ((bound y hy).trans le)
  | obtain ⟨y,hy,le⟩ := other.mpr ⟨x,hx,hv.le⟩
    exact (not_le_of_gt hlt) ((bound y hy).trans le)
end Transfer39
#print axioms Transfer39.incompatible
