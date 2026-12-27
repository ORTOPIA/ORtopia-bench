namespace Transfer39
theorem incompatible :
    ¬ ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      ((∃ x, (WholeReference.model p).feasible d x) ↔ ∃ y, (submitted p).feasible d y) := by
  intro shared
  obtain ⟨p,d,hd,side⟩ := ortopiaTransfer
  rcases side with ⟨feas,empty⟩ | ⟨feas,empty⟩
  · exact empty ((shared p d hd).mp feas)
  · exact empty ((shared p d hd).mpr feas)
end Transfer39
#print axioms Transfer39.incompatible
