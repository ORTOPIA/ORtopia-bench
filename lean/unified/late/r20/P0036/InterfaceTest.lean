import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨1,1,0,0,0⟩
def curved (d : Input exP) : Input exP :=
  { d with response := fun _ v _ => |v 0| + 1, responseAtZero := fun _ v _ => |v 0| }
theorem zero (d : Input exP) (v : V exP) :
    lhs (curved d) 0 v 0 0 = |v 0| := by simp [lhs, curved]
theorem positive (d : Input exP) (v : V exP) :
    lhs (curved d) 0 v 1 0 = |v 0| + 1 := by simp [lhs, curved]
end Tests
end
