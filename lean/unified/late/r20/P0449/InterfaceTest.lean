import WholeReference

noncomputable section
open FleetContinuationScopes
theorem incompatible {p : Parameter} (z : StageInput p) (x : Decision p)
    (h : ∃ i j l, z.data.allowed l = false ∧ 0 < x.send i j (some l)) :
    (WholeReference.model p).value (.inl z) x = ⊤ :=
  positiveIncompatibleDispatchCostsInfinity .supplied z.data z.period x h
theorem zeroSend {p : Parameter} (z : StageInput p) (x : Decision p)
    (h : ¬∃ i j l, z.data.allowed l = false ∧ 0 < x.send i j (some l)) :
    (WholeReference.model p).value (.inl z) x < ⊤ :=
  noIncompatibleDispatchHasFiniteCost .supplied z.data z.period x h
theorem noExtraFilter {p : Parameter} (z : StageInput p) :
    (WholeReference.model p).accepts (.inl z) ↔ (stageModel .supplied p).accepts z := Iff.rfl
#print axioms incompatible
#print axioms zeroSend
end
