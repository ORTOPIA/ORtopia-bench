import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
variable {p : GParam}
lemma unchangedData (d : GInput p) (h : validDelay d) : encode d = d := by
  have h₀ : (fun i => (d.prescribed i).map (fun t => max 0 t)) = d.prescribed := by
    funext i
    cases q : d.prescribed i with
    | none => rfl
    | some t => simp [max_eq_right (h i t q)]
  unfold encode
  rw [h₀]
theorem result (p : GParam) :
    PlanGraph.Equivalent (delayScope p) (effective p) ∧
    ∀ d : GInput p, (model p).accepts d → validDelay d →
      encode d = d ∧ ∀ x v, PlanGraph.Reachable (model p) d x v ↔
        ∃ y : GPlan p, (submitted p).feasible d y ∧ mask d y = x ∧
          (submitted p).value d y = v := by
  refine ⟨unadapted p,?_⟩
  intro d hd h
  exact ⟨unchangedData d h,(unadapted p).2 d ⟨hd,h⟩⟩
end R15
end
#check R15.result
#print axioms R15.result
