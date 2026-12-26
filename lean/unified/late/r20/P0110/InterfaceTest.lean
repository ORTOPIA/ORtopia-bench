import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
def asymmetric (d : Data) : Data := { d with travelTime := fun j => if j.val = 0 then 2 else if j.val = 9 then 1 else 5 }
theorem unequalReturn (d : Data) : travel (asymmetric d) 0 = 2 ∧ travel (asymmetric d) 9 = 1 ∧
    travel (asymmetric d) 18 = 5 := ⟨rfl,rfl,rfl⟩
end Tests
end
