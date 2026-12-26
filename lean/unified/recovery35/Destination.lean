set_option autoImplicit false
-- The reference does not constrain a transfer counter at its own
-- destination. Every value of every omitted counter can be put back.
theorem ortopiaRecovery : ∀ p : GParam,
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ x v,
      (PlanGraph.Reachable (WholeReference.model p) d x v ↔
       PlanGraph.Reachable (submitted p) d (Intermodal.pad d x) v) ∧
      (PlanGraph.Reachable (submitted p) d x v →
       PlanGraph.Reachable (WholeReference.model p) d x v) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  constructor
  · constructor
    · exact fun h => ((fullClaim p).2 d hd _ _).mp (by
        obtain ⟨w,hw,he,hv⟩ := h
        exact ⟨w,hw,congrArg (Intermodal.pad d) he,hv⟩)
    · rintro ⟨w,hw,he,hv⟩
      change w = Intermodal.pad d x at he
      subst w
      exact ⟨x,(Intermodal.both d hd x).mpr hw,rfl,(Intermodal.costs d x).trans hv⟩
  · rintro ⟨w,hw,he,hv⟩
    change w = x at he
    subst w
    have eq := Intermodal.fixing d x hw.2.2.2.2.2.2.2.1
    refine ⟨x,(Intermodal.both d hd x).mpr (by rwa [eq]),rfl,?_⟩
    exact (Intermodal.costs d x).trans (by rwa [eq])
#print axioms ortopiaRecovery
