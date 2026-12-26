import InterfaceTest
open WholeReference
theorem pathComparison (p : Parameter) :
    ModelJudge.Equivalent (model p) (submitted p) := by
  refine ModelJudge.equivalentOfTransfers rfl (fun _ => Iff.rfl) ?_ ?_
  · intro d _ x h
    exact ⟨(x.cumulative,x.purchase),h,rfl,(incomeAgrees d d.duration x (best d p)).symm⟩
  · intro d _ x h
    exact ⟨⟨x.1,x.2⟩,h,rfl,incomeAgrees d d.duration ⟨x.1,x.2⟩ (best d p)⟩
#print axioms pathComparison
