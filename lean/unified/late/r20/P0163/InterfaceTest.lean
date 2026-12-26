import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨1,2,1,1,2⟩
def parallel (d : Input exP) : Input exP :=
  { d with ends := fun _ => (0,1)
           travel := fun e => if e.val = 0 then 1 else 4
           emptyEnergy := fun e => if e.val = 0 then 8 else 2 }
def ride (e : Road exP) : Trip exP :=
  ⟨0,fun _ => e,fun j => j,none,fun _=>0,fun _=>9,fun _=>0,fun _=>0⟩
theorem parallelTimes (d : Input exP) : (parallel d).ends 0 = (parallel d).ends 1 ∧
    finish (parallel d) (ride 0) 0 = 1 ∧ finish (parallel d) (ride 1) 0 = 4 := ⟨rfl,rfl,rfl⟩
theorem parallelEnergy (d : Input exP) :
    remaining (parallel d) (ride 1) 0 = (9 - 2 : ℝ) := rfl
end Tests
end
