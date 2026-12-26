set_option autoImplicit false
noncomputable section
-- Recover the entire original graph through the *published* observation.
-- A function of private variables alone cannot inhabit this type.
theorem ortopiaRecovery : ∀ p : GParam,
    ∃ recover : GInput p → GPlan p → GPlan p,
      PlanGraph.Equivalent (WholeReference.model p)
        {submitted p with observe := fun d y => recover d ((submitted p).observe d y)} := by
  intro p
  exact ⟨fun d x => {x with
      guaranteed := fun v j => if v ∈ d.targetG j then x.guaranteed v j else 0
      spot := fun v w => if v ∈ d.targetS w then x.spot v w else 0},
    effective p⟩
end
#print axioms ortopiaRecovery
