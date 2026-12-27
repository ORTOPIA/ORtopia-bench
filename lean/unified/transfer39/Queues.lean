namespace Transfer39
open LearningQueues
-- The submitted LP may contain dominated flows. Its attainable-reward
-- tests agree with the physical model exactly when a physical optimum
-- exists. Do not assume this limit exists on every admissible input.
theorem physical :
    ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
      (WholeReference.model p).sense = .max ∧ (submitted p).sense = .max ∧
      ((∃ x, (WholeReference.model p).feasible d x) ↔
        ∀ v : ℝ,
        ((∃ x, (WholeReference.model p).feasible d x ∧ v ≤ (WholeReference.model p).value d x) ↔
          ∃ y, (submitted p).feasible d y ∧ v ≤ (submitted p).value d y)) := by
  intro p d hd
  refine ⟨rfl,rfl,?_⟩
  constructor
  · rintro ⟨x,hx⟩ v
    constructor
    · rintro ⟨z,hz,hv⟩
      exact ⟨z,hz.1,hv⟩
    · rintro ⟨y,hy,hv⟩
      exact ⟨x,hx,hv.trans (hx.2.2.2 y hy)⟩
  · intro shared
    have vertices : ∀ x, (∃ a, d.basic a = x) ↔ vertex d d.epsilon x :=
      hd.2.2.2.2.2.2.2.1
    have ok : (submitted p).feasible d (d.basic 0) :=
      ((vertices _).mp ⟨0,rfl⟩).1
    obtain ⟨x,hx,_⟩ := (shared ((submitted p).value d (d.basic 0))).mpr
      ⟨_,ok,le_rfl⟩
    exact ⟨x,hx⟩
end Transfer39
#print axioms Transfer39.physical
