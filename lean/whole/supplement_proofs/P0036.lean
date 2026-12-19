import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
-- The declared procurement dimension n is strictly positive in the submission.
def p : Parameter := ⟨0,0,0,0,0⟩
def d : Input p where
  cost := fun _ => 0
  resource := fun _ _ => 0
  capacity := fun _ => 0
  response := fun _ _ _ => 0
  responseBias := fun _ _ => 0
  limit := fun _ _ => 0
  limitBias := fun _ => 0
  sample := fun _ _ => 0
  dualNorm := fun _ => 0
  radius := 0
  risk := 1/2
  lowerBound := 0
open private WholeReference.normData WholeReference.dot from WholeReference
theorem certificate : (model p).accepts d ∧ ¬ (0 < p.decisions) := by
  constructor
  · change _ ∧ _ ∧ _ ∧ WholeReference.normData _ ∧ _ ∧ _
    refine ⟨le_rfl, by norm_num [d], by norm_num [d], ?_, fun _ _ _ => rfl, ?_⟩
    · refine ⟨fun _ => ⟨le_rfl,⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩⟩, ?_, ?_⟩
      · intros;norm_num [d]
      · intros;simp [d]
    · intros;simp [d,WholeReference.dot]
  · decide
#print axioms certificate
end
end Supplemental
