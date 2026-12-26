import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ()
def d : Input p where
  lengthRoad := 1
  widthRoad := 1
  capacity := 1
  trunk := 1
  minHead := 1
  maxHead := 1
  walkSpeed := 1
  busSpeed := 1
  fixedLoss := 0
  alight := 0
  board := 0
  toTrunk := 0
  toFeeder := 0
  timeValue := 1
  stopRate := 0
  distanceRate := 0
  fleetRate := 0
  pickup := fun _ _ => 0
  dropoff := fun _ _ => 0
  continuousArea := fun _ _ _ => True
  integral := fun _ _ _ => 0
  areaIntegral := fun _ _ _ => 0
  finiteLine := fun _ _ => True
  finiteArea := fun _ _ f => f 0 0 = 1
def x : Plan p := ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 1⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have err := h.2.2.2.2.2.1
    norm_num [d,x] at err
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
