import Submission
open WholeReference
theorem fullComparison (a : Parameter) : ModelJudge.Equivalent (model a) (submitted a) := by
  refine ModelJudge.equivalentOfTransfers rfl (fun _ => Iff.rfl) ?_ ?_
  · intro d hd x hx
    exact ⟨(x.subsidy,x.price,x.units), ⟨hx.1,hx.2.1,hx.2.2.2,hx.2.2.1⟩, rfl, rfl⟩
  · intro d hd t ht
    exact ⟨⟨t.1,t.2.1,t.2.2⟩, ⟨ht.1,ht.2.1,ht.2.2.2,ht.2.2.1⟩, rfl, rfl⟩
#print axioms fullComparison
