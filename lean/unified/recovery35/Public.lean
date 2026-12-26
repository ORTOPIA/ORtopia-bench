set_option autoImplicit false
noncomputable section
-- Recover the entire original graph through the *published* observation.
-- A function of private variables alone cannot inhabit this type.
theorem ortopiaRecovery : ∀ p : GParam,
    ∃ recover : GInput p → GPlan p → GPlan p,
      PlanGraph.Equivalent (WholeReference.model p)
        {submitted p with observe := fun d y => recover d ((submitted p).observe d y)} := by
  intro p
  obtain ⟨out,h⟩ := StrictCheck.Decoded p
  exact ⟨out,h⟩
end
#print axioms ortopiaRecovery
