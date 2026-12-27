/- The initial state belongs to the data adapter. It is never selected
   by either plan. The standard reference starts empty on every input.
   The transfer preserves orders at every admissible state, including
   states that are never visited, and the unmodified objective. -/
noncomputable section
namespace Scope39
open Pipeline PipelineInitializationScopes
theorem unchanged {p : GParam} (d : GInput p) (x : GPlan p) (n : ℕ) :
    Pipeline.tail (stock d) x n = Pipeline.tail d x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t s
    rw [Pipeline.tail, Pipeline.tail, ih]
    rfl

theorem valid (p : GParam) :
    (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, ((WholeReference.model p).feasible (stock d) x ↔
          (WholeReference.model p).feasible d x) ∧
          (WholeReference.model p).value (stock d) x = (WholeReference.model p).value d x) ∧
      (∀ x, (WholeReference.model p).feasible d x →
        ∃ y, (submitted p).feasible (stock d) y ∧
          (∀ t s, Pipeline.valid s → ((submitted p).observe (stock d) y).orders t s =
            ((WholeReference.model p).observe d x).orders t s) ∧
          (submitted p).value (stock d) y = (WholeReference.model p).value d x) ∧
      (∀ y, (submitted p).feasible (stock d) y →
        ∃ x, (WholeReference.model p).feasible d x ∧
          (∀ t s, Pipeline.valid s → ((WholeReference.model p).observe d x).orders t s =
            ((submitted p).observe (stock d) y).orders t s) ∧
          (WholeReference.model p).value d x = (submitted p).value (stock d) y) := by
  refine ⟨rfl,?_⟩
  intro d hd
  refine ⟨?_,?_,?_⟩
  · intro x
    refine ⟨Iff.rfl,?_⟩
    exact (Pipeline.start (stock d) x).trans
      ((by unfold Pipeline.table; rw [unchanged] :
        Pipeline.table (stock d) x 0 (root p) = Pipeline.table d x 0 (root p)).trans
        (Pipeline.start d x).symm)
  · intro x hx
    exact ⟨_,Pipeline.forward d hd.1 x hx,fun _ _ _ => rfl,(Pipeline.start d x).symm⟩
  · intro y hy
    exact ⟨_,Pipeline.back (cdf_measurable p) d y hy,fun _ _ hs => if_pos hs,
      (Pipeline.start d _).trans
        (Pipeline.same d y hy (p.horizon+p.lead) 0 (root p)
          ⟨le_rfl,fun _ => le_rfl⟩ (Nat.zero_add _)).symm⟩
end Scope39
end
#print axioms Scope39.valid
