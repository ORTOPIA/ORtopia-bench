import Gate
open ModelJudge PlanGraph WholeReference
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace ScopeAudit
variable {I P V : Type} {g b : Model I P V}

/-- A common accepted input and a precise public pair in exactly one graph.
    A different objective direction alone cannot establish this result. -/
def Mismatch (g b : Model I P V) : Prop :=
  ∃ d, g.accepts d ∧ ∃ p v,
    (Reachable g d p v ∧ ¬ Reachable b d p v) ∨
    (Reachable b d p v ∧ ¬ Reachable g d p v)

theorem pair (hs : g.sense = b.sense) (h : ¬ Strict.AllFeasible g b) :
    Mismatch g b := by
  classical
  by_contra hv
  apply h
  apply Strict.allFeasible_iff.mpr
  refine ⟨hs, ?_⟩
  intro d hd p v
  constructor
  · intro a
    by_contra c
    exact hv ⟨d,hd,p,v,.inl ⟨a,c⟩⟩
  · intro a
    by_contra c
    exact hv ⟨d,hd,p,v,.inr ⟨a,c⟩⟩

def DifferentSense (g b : Model I P V) := g.sense ≠ b.sense

end ScopeAudit

namespace ScopeAudit
variable {I P V : Type}

/-- The very same reference witness works against every unmodified model
that satisfies this necessary row on shared pairs at that input.
No hypothesis about impossible states or other instances is needed. -/
def Obstruction (g : Model I P V) (row : I → P → V → Prop) : Prop :=
  ∃ d, g.accepts d ∧ ∃ p v, Reachable g d p v ∧ ¬ row d p v ∧
    ∀ m : Model I P V,
      (Reachable m d p v → row d p v) →
      ¬ Reachable m d p v ∧ ¬ Strict.AllFeasible g m

theorem isolate {g : Model I P V} {row : I → P → V → Prop}
    (hs : g.sense = indexedSheet.sense)
    (h : ¬ Strict.AllFeasible g (Bound.restrict g row)) :
    Obstruction g row := by
  classical
  obtain ⟨d,hd,p,v,hp⟩ := pair (b := Bound.restrict g row) hs h
  rcases hp with ⟨hr,hm⟩ | ⟨⟨x,hx,ho,hv⟩,hn⟩
  · have bad : ¬ row d p v := by
      intro hb
      obtain ⟨x,hx,ho,hv⟩ := hr
      exact hm ⟨x,⟨hx,by rw [ho,hv]; exact hb⟩,ho,hv⟩
    refine ⟨d,hd,p,v,hr,bad,?_⟩
    intro m honest
    have miss : ¬ Reachable m d p v := fun r => bad (honest r)
    exact ⟨miss,fun he => miss (((Strict.allFeasible_iff.mp he).2 d hd p v).mp hr)⟩
  · exact False.elim (hn ⟨x,hx.1,ho,hv⟩)
end ScopeAudit

theorem scopeWitness : ScopeAudit.Obstruction (WholeReference.model p510Parameter)
      (fun i x v => i = p510Input → p510ScreenRows p510Parameter p510Input x v) := by
  apply ScopeAudit.isolate
  · rfl
  exact checkedBridge p510Parameter concrete510 _
#print axioms scopeWitness
