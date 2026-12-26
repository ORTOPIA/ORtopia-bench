import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨Unit,1⟩
def d : Input p where
  upstream := 0
  routing := fun _ => 0
  eta := fun _ => 0
  beta := fun _ => 0
  initial := fun _ => 0
  hold := fun _ => 1
  ctrlCost := fun _ => 1
  serviceSCV := fun _ => 1
  serviceRate := 1
  arrivalSCV := 0
  discountRate := 1
  cov := fun _ _ => 1
  positiveDefinite := fun _ => True
  brownian := fun _ _ => True
  noise := fun _ _ _ => 1
  stateOf := fun _ _ _ _ => 0
  pushOf := fun _ _ _ _ => 0
  measurablePolicy := fun _ => True
  continuousPath := fun _ => True
  nonanticipating := fun _ => True
  incrementMass := fun _ _ => 0
  almostSure := fun e => e ()
  expectation := fun f => f ()
  integral := fun _ _ => 1
  halfLineIntegral := fun _ => 0
def x : Plan p := ⟨fun _ _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,Fin.forall_fin_one]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have err := (h.2.1.2 0).2
    norm_num [d] at err
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
