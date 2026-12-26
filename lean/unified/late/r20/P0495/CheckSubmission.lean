import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open TransitReplay
theorem settingsOK {p : WholeReference.Parameter} (d : TransitReplay.Input p) :
    Candidate.settings d.gamma d.beta :=
  ⟨d.operating.2.1,d.operating.2.2.1,d.operating.2.2.2.1⟩
theorem endsImpliesMandatory {p : WholeReference.Parameter} (d : TransitReplay.Input p)
    (w : World p) (h : ends d w) : Candidate.mandatory d w := by
  refine ⟨h.2.2.1,h.2.2.2.1,?_⟩
  intro a ha hm
  obtain ⟨_,_,_,_,b,hb,hid,_,hd,hv⟩ := h.2.2.2.2 a ha hm
  exact ⟨b,hb,hid,hd,hv⟩
#print axioms endsImpliesMandatory
end
