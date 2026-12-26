set_option autoImplicit false
noncomputable section
namespace Reform38
open WholeReference RemovingEndpoints

-- Costs may improve on a nonoptimal redundant route. The shortcut sends
-- each optimum to an optimum at the same cost. The other direction uses
-- the submitted route itself, without solving the reference problem.
theorem valid : ∀ p : WholeReference.Parameter,
    (WholeReference.model p).sense = .min ∧ (_root_.submitted p).sense = .min ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x →
        (_root_.submitted p).feasible d (shortcut x) ∧
        (_root_.submitted p).value d (shortcut x) ≤ (WholeReference.model p).value d x) ∧
      (∀ y, (_root_.submitted p).feasible d y →
        (WholeReference.model p).feasible d y ∧
        (WholeReference.model p).observe d y = (_root_.submitted p).observe d y ∧
        (WholeReference.model p).value d y = (_root_.submitted p).value d y) ∧
      (∀ x, refMin p d x → draftMin p d (shortcut x) ∧
        (_root_.submitted p).value d (shortcut x) = (WholeReference.model p).value d x) ∧
      (∀ y, draftMin p d y → refMin p d y ∧
        (WholeReference.model p).value d y = (_root_.submitted p).value d y) ∧
      (∀ b : ℝ, (∃ x, (WholeReference.model p).feasible d x ∧
                   (WholeReference.model p).value d x ≤ b) ↔
          ∃ y, (_root_.submitted p).feasible d y ∧ (_root_.submitted p).value d y ≤ b) := by
  intro p
  refine ⟨rfl,rfl,?_⟩
  intro d hd
  exact ⟨fun _ h => ⟨RemovingEndpoints.backward h,RemovingEndpoints.dominates hd h⟩,
         forward177 p d, fun x => (optimumMap p d hd x).1,
         fun y => (optimumMap p d hd y).2, (threshold31 p d hd).2.2.1⟩

end Reform38
end
#print axioms Reform38.valid
