import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Data.ENNReal.Real
open WholeReference
set_option maxHeartbeats 1900000
noncomputable section
-- Abstract operator counterexample only. Both operators are positive linear,
-- but the interface does not require nested and area integrals to agree.
private def data528 : Input () where
  lengthRoad := 1
  widthRoad := 1
  capacity := 1
  trunk := 1
  minHead := 1
  maxHead := 1
  walkSpeed := 1
  busSpeed := 1
  fixedLoss := 0
  alight := 1
  board := 0
  toTrunk := 0
  toFeeder := 0
  timeValue := 1
  stopRate := 0
  distanceRate := 0
  fleetRate := 1
  pickup := fun _ _ => 1
  dropoff := fun _ _ => 0
  continuousArea := fun _ _ _ => True
  integral := fun _ _ _ => 0
  areaIntegral := fun _ _ f => f 0 0
  finiteLine := fun _ _ => True
  finiteArea := fun _ _ _ => True

private def trip528 : Plan () where
  spacing := fun _ => 1
  headP := fun _ => 1
  headD := fun _ => 1
  stopGap := fun _ _ => 1

theorem wholeModel :
    ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model ()).accepts data528 := by norm_num [model,data528]
  have ht : (submitted ()).feasible data528 trip528 := by
    unfold submitted
    norm_num [data528,trip528,GInput,GPlan,GParam,GValue]
  have hv := ((h ()).2 data528 hd trip528 ((submitted ()).value data528 trip528)).mpr
    ⟨trip528,ht,rfl,rfl⟩
  rcases hv with ⟨⟨x,v⟩,hx,he,hr⟩
  change x = trip528 at he
  subst x
  have hy : evaluateCost data528 trip528 = some v := hx.2.2.2.2
  change v = (submitted ()).value data528 trip528 at hr
  rw [hr] at hy
  unfold submitted at hy
  norm_num [evaluateCost,allFinite,definedProducts,classify,finiteCost,data528,trip528,GInput,GPlan,GParam,GValue] at hy
end
