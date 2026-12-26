import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨2,2,0,1,1,1⟩
def variableRates (d : Input exP) : Input exP :=
  { d with initialBattery := fun k => if k.val = 0 then 1 else 4
           reserve := fun k => if k.val = 0 then 0 else 2
           direct := fun _ => 7
           rideRate := fun r => if r.val = 0 then 3 else 9 }
example (d : Input exP) : (variableRates d).initialBattery 0 = 1 ∧ (variableRates d).initialBattery 1 = 4 ∧
    (variableRates d).reserve 1 = 2 ∧ (variableRates d).rideRate 1 = 9 := ⟨rfl,rfl,rfl,rfl⟩
theorem ratesApplied (d : Input exP) (x : Plan exP) :
    (model exP).value d x = (∑ k, ∑ c, ∑ m, (x.contribution c k true m-x.contribution c k false m)) +
      d.distanceRate*(∑ k, ∑ i, ∑ j, d.distance i j*(if x.drive i j k then 1 else 0)) +
      (∑ r, d.rideRate r*x.excessRide r) := rfl
end Tests
end
