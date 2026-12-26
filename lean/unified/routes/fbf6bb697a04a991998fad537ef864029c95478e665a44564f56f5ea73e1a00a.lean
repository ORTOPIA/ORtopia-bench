import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- Domain test only. An admissible input to the old comparator need
-- not be a valid interpretation of the original problem's primitives.
abbrev p : Parameter := ⟨Unit,Unit,Unit⟩
def d : Input p := ⟨1,2,1,1,1,1,fun _ => 2,fun _ => True,
    fun _ => True,fun _ => True,fun _ => True,id,id,fun _ _ => 0,
    fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ => 0⟩
theorem result : (model p).accepts d ∧ (d.expect d.full (fun _ => 1) = 0) := by
  norm_num [model,p,d,Fin.sum_univ_one,Fin.forall_fin_one,Fin.exists_fin_one]
#print axioms R17.result
#check R17.result
end R17
end
