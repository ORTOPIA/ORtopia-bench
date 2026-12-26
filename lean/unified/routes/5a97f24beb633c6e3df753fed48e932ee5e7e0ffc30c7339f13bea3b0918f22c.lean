import Proof
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
noncomputable section
namespace StrictCheck
def sameValues {I P V : Type} (a b : ModelJudge.Model I P V) : Prop :=
  a.sense = b.sense ∧ ∀ d, a.accepts d → ∀ v,
    ((∃ x, a.feasible d x ∧ a.value d x = v) ↔ ∃ y, b.feasible d y ∧ b.value d y = v)
theorem project {I P V : Type} {a b : ModelJudge.Model I P V}
    (h : PlanGraph.Equivalent a b) : sameValues a b := by
  refine ⟨h.1, ?_⟩
  intro d hd v
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨y,hy,_,hw⟩ := (h.2 d hd (a.observe d x) v).mp ⟨x,hx,rfl,hv⟩
    exact ⟨y,hy,hw⟩
  · rintro ⟨y,hy,hv⟩
    obtain ⟨x,hx,_,hw⟩ := (h.2 d hd (b.observe d y) v).mpr ⟨y,hy,rfl,hv⟩
    exact ⟨x,hx,hw⟩
theorem Values : ∀ p : GParam,
    sameValues (WholeReference.model p) (submitted p) := by
  intro p
  have h := project (normalizedBoth p)
  unfold sameValues at h ⊢
  exact h
end StrictCheck
end
#print axioms StrictCheck.Values
#check StrictCheck.Values
