import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev network : Parameter := ⟨2,0,fun i => i.val+1,1,0,fun _ => 1,fun _ => 2,fun _ => 1⟩
example (d : Input network) :
    let dd : Input network := {d with
      truckVolume := fun i => if i.val = 0 then 6 else 8
      emptyVolume := fun _ => 5
      regionalVolume := fun _ => 3 }
    dd.truckVolume 0 = 6 ∧ dd.truckVolume 1 = 8 ∧ dd.emptyVolume 0 = 5 ∧ dd.regionalVolume 0 = 3 :=
  ⟨rfl,rfl,rfl,rfl⟩
example {p : Parameter} (d : Input p) (x : Plan p) (i : Supplier p) (j : Day p) (h : shipping d x i j) :
    emptyWeight d x i j ftl ≤ d.emptyWeightMax i * x.emptyTrucks i j := h.2.2.2.2.2.1

end
