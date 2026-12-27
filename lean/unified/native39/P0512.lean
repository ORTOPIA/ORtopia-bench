namespace Switch39
open WholeReference
-- For every input the only additional post-state IC tests concern starts.
-- This statement is about the IC rows, not about the rest of a contract.
theorem starts {q : GParam} (d : GInput q) (x : GPlan q)
    (hx : (submitted q).feasible d x) :
    (∀ h, d.after x.planned x.intensity h →
      d.arrivalGain x.paid x.planned x.intensity h ≥ d.effort / (d.mu - d.baseRate)) ↔
    (∀ h, d.after x.planned x.intensity h → ¬d.before x.planned x.intensity h →
      d.arrivalGain x.paid x.planned x.intensity h ≥ d.effort / (d.mu - d.baseRate)) := by
  constructor
  · exact fun test h post _ => test h post
  · intro check h post
    by_cases prior : d.before x.planned x.intensity h
    · exact hx.2.2.2.2.2.2.2.2 h prior
    · exact check h post prior

open WorkStart
-- This clock fixes the gain and state for every contract. It is a
-- diagnostic for the abstract interface, not a law for general controls.
theorem summaryOnly {Ω : Type} [Nonempty Ω] (m : Counts Ω) :
    (WholeReference.model (p Ω)).accepts (data m) ∧
    (∃ y, (submitted (p Ω)).feasible (data m) y) ∧
    ¬ ∃ x, (WholeReference.model (p Ω)).feasible (data m) x := by
  refine ⟨WorkStart.accept m,⟨_,WorkStart.admit m⟩,?_⟩
  rintro ⟨x,h⟩
  have ic := h.2.2.2.2.2.2.2.2.1 start
  norm_num [data,post,pre,gain,start] at ic
end Switch39
#print axioms Switch39.starts
#print axioms Switch39.summaryOnly
