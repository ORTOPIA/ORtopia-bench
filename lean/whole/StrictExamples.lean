import StrictDecision

namespace StrictExamples
open ModelJudge PlanGraph
set_option autoImplicit false

abbrev gold : Model Bool Nat Nat where
  Raw := fun _ => Nat
  accepts := fun _ => True
  feasible := fun _ x => x ≤ 2
  observe := fun _ x => x
  value := fun _ x => x
  sense := .min

-- Same optimal decision and cost, but decision 2 was pruned on one input.
-- Rejecting this input in the submission does not remove the obligation.
abbrev pruned : Model Bool Nat Nat :=
  { gold with accepts := fun d => d = false,
              feasible := fun d (x : Nat) => x ≤ 2 ∧ (d = true → x ≠ 2) }

theorem lostNonoptimal : ¬ Strict.AllFeasible gold pruned := by
  apply Strict.missingPair true (by trivial) 2 2
  intro h
  obtain ⟨y, hy, e, _⟩ := h.mp ⟨(2 : Nat), Nat.le_refl _, rfl, rfl⟩
  exact hy.2 rfl e

-- Same sets of decisions and values, same minimum (0,0), different pairs.
abbrev swapped : Model Bool Nat Nat :=
  { gold with value := fun _ (x : Nat) => if x = 1 then 2 else if x = 2 then 1 else x }

theorem wrongPair : ¬ Strict.AllFeasible gold swapped := by
  apply Strict.missingPair false (by trivial) 1 1
  intro h
  obtain ⟨y, _, e, v⟩ := h.mp ⟨(1 : Nat), by exact (show (1 : Nat) ≤ 2 by decide), rfl, rfl⟩
  change (y : Nat) = 1 at e
  subst y
  exact (by decide : (2 : Nat) ≠ 1) v

-- An unrestricted private lift can report a worse value at the same decision.
abbrev extra : Model Bool Nat Nat where
  Raw := fun _ => Nat × Nat
  accepts := fun _ => True
  feasible := fun _ x => x.1 ≤ 2
  observe := fun _ x => x.1
  value := fun _ x => x.1 + x.2
  sense := .min

theorem extraValue : ¬ Strict.AllFeasible gold extra := by
  apply Strict.missingPair false (by trivial) 0 1
  intro h
  obtain ⟨y, _, e, v⟩ := h.mpr ⟨(0,1), by exact (show (0 : Nat) ≤ 2 by decide), rfl, rfl⟩
  exact (by decide : (0 : Nat) ≠ 1) (Eq.trans e.symm v)

abbrev privateLift : Model Bool Nat Nat :=
  { extra with value := fun _ x => x.1 }

theorem auxiliaries : Strict.AllFeasible gold privateLift := by
  refine ⟨rfl, ?_, ?_⟩
  · intro _ _ x hx
    exact ⟨(x,0), hx, rfl, rfl⟩
  · intro _ _ x hx
    exact ⟨x.1, hx, rfl, rfl⟩

theorem wrongDirection :
    ¬ Strict.AllFeasible gold {gold with sense := .max} :=
  fun h => (by decide : Sense.min ≠ Sense.max) h.1

end StrictExamples
#print axioms PlanGraph.Strict.allFeasible_iff
#print axioms PlanGraph.Strict.refuted_iff
#print axioms StrictDecision.pass_sound
#print axioms StrictDecision.reject_missing_pair
#print axioms StrictExamples.lostNonoptimal
#print axioms StrictExamples.wrongPair
#print axioms StrictExamples.extraValue
#print axioms StrictExamples.auxiliaries
#print axioms StrictExamples.wrongDirection

