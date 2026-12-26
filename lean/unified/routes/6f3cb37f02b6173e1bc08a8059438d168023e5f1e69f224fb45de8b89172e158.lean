import Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
abbrev p : Parameter := ⟨1,1,1⟩
def d : Input p := ⟨fun _ _ => true,∅,∅,∅,fun _ _ => 0,fun _ _ => 0,
    fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
-- N is a subset of C x C, with self shipments set to zero by transport_boundary.
-- The old comparison filters the entire input before inspecting any flow.
theorem result : d.arc 0 0 = true ∧ ¬ (model p).accepts d := by
  refine ⟨rfl,?_⟩
  intro h
  have h0 : true = false := h 0
  contradiction
#print axioms R17.result
#check R17.result
end R17
end
