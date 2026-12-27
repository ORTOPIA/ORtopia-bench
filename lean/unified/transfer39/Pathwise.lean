namespace Transfer39
theorem incompatible :
    (∀ p : GParam, (WholeReference.model p).sense = .max ∧ (submitted p).sense = .max) ∧
    ¬ ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      ∀ x, (WholeReference.model p).feasible d x →
      ∃ y, (submitted p).feasible d y ∧
        ∀ ω, (WholeReference.model p).value d x ω ≤ (submitted p).value d y ω := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_⟩
  intro recover
  obtain ⟨p,d,hd,_,⟨x,hx,ge⟩,impossible⟩ := ortopiaTransfer
  obtain ⟨y,hy,better⟩ := recover p d hd x hx
  exact impossible ⟨y,hy,fun ω => (ge ω).trans (better ω)⟩
end Transfer39
#print axioms Transfer39.incompatible
