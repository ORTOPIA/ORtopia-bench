namespace PickFinish
open WholeReference PlanGraph
noncomputable section
variable {p : Parameter}
-- Keep the submitted upper bound. Compare every attainable deadline, not just optimal cost.
def atMost (m : ModelJudge.Model (Input p) (Plan p) ℝ) (d : Input p) (y : Plan p) (b : ℝ) :=
  ∃ v, v ≤ b ∧ Reachable m d y v

def untrimmed (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  { numbered p with accepts := legal, observe := fun _ x => clean x.1 }

theorem deadlineIff (d : Input p) (hd : legal d) (y : Plan p) (b : ℝ) :
    atMost (refGraph p) d y b ↔ atMost (untrimmed p) d y b := by
  constructor
  · rintro ⟨v,hv,hr⟩
    obtain ⟨x,hx,hp,he⟩ := ((operational p).2 d hd y v).mp hr
    exact ⟨v,hv,x,hx.1,hp,he⟩
  · rintro ⟨v,hv,⟨x,u⟩,hx,hp,he⟩
    change u = v at he
    obtain ⟨t,ht,hy⟩ := lower d hd x u hx
    change clean x = y at hp
    exact ⟨t,ht.trans (he.le.trans hv),(clean x,t),hy,(undo x).trans hp,rfl⟩

theorem exactTight : ∀ p, Equivalent (refGraph p) (candGraph p) := operational
end
end PickFinish
#print axioms PickFinish.deadlineIff
#print axioms PickFinish.exactTight
