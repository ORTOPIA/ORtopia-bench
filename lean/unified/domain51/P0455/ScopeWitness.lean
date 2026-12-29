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

theorem scopeWitness : ∀ (E X D : Type)
    (k : SourceKernel.Contract (Market455.Original E) X (WholeReference.Plan p455Parameter)
      (WholeReference.Value p455Parameter) D),
    ScopeAudit.Mismatch (WholeReference.model p455Parameter)
      (Market455.transport Market455.project
        (SourceKernel.executable (Market455.interpret Market455.project k) indexedSheet)) := by
  intros
  apply ScopeAudit.pair
  · rfl
  apply checkedBridge
#print axioms scopeWitness
