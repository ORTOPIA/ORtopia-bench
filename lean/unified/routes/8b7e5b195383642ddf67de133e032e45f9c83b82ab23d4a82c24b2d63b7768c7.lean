import Proof
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
noncomputable section
namespace StrictCheck
def Decode {I P V : Type} (a b : ModelJudge.Model I P V) : Prop :=
  ∃ out : (d : I) → b.Raw d → P, PlanGraph.Equivalent a {b with observe := out}
theorem recover {I P V : Type} {a b : ModelJudge.Model I P V}
    (h : PlanGraph.Equivalent a b) : Decode a b := ⟨b.observe,h⟩
theorem Decoded : ∀ p : GParam,
    Decode (WholeReference.model p) (submitted p) := by
  intro p
  have h := recover (effective p)
  unfold Decode at h ⊢
  exact h
end StrictCheck
end
#print axioms StrictCheck.Decoded
#check StrictCheck.Decoded
