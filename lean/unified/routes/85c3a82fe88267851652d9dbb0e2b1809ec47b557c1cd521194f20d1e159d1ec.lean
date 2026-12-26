import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
open private WholeReference.pair WholeReference.relaxation from WholeReference
namespace Audit75
abbrev p : GParam := ⟨1,1,fun _ => 1⟩
def d : GInput p := ⟨fun _ _ _ => true, fun _ _ => false, fun _ _ => 1, 2, 1⟩
def rawValidM {q : GParam} (u : GInput q) : Prop := 0 ≤ u.horizon ∧ u.horizon ≤ u.bigM
theorem result :
    (WholeReference.model p).accepts d ∧ (submitted p).accepts d ∧ ¬ rawValidM d := by
  refine ⟨⟨by norm_num [d],by norm_num [d],by intros; norm_num [d],?_,?_⟩,True.intro,
    by norm_num [rawValidM,d]⟩
  · exact ⟨fun _ => 0,by simp [d]⟩
  · intro x _ _ _ i j r h
    have hij : i = j := Subsingleton.elim _ _
    exact (lt_irrefl _ (hij ▸ h.1 : j < j)).elim
end Audit75
end
#check Audit75.result
#print axioms Audit75.result
