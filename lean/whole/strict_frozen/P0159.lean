import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 5500000

namespace FleetEligibility
/- Reference routeData permits an electric bus with a compatible plug.
   The published consistency test only implies compatibility from eligibility,
   not the converse. The frozen AST requires the converse for a positive count. -/
abbrev q : Parameter := ⟨1,1,1,1,1,1⟩
def datum : Input q where
  electric := fun _ => {0}
  conventional := fun _ => ∅
  oldBus := fun _ => false
  oldType := fun _ => 0
  charger := fun _ => {0}
  onRoute := fun _ => ∅
  eligibleRoutes := fun _ _ => ∅
  eligibleBuses := fun _ _ => ∅
  alternatives := fun _ _ _ => {0}
  stops := fun _ _ _ _ => ∅
  required := fun _ _ _ _ => 0
  depot := fun _ => false
  existingSite := fun _ => false
  existingPlant := fun _ => false
  powerSites := fun _ => ∅
  oldLinks := fun _ => ∅
  oldPlugs := fun _ _ => 0
  oldPoints := fun _ _ => 0
  maxPoints := fun _ => 1
  plugsPerPoint := fun _ => 1
  busLimit := fun _ _ => 1
  oldFleet := fun _ _ => 0
  oldConventional := fun _ _ => 0
  oldUsing := fun _ _ _ => 0
  busCapacity := fun _ => 1
  demand := fun _ => 1
  target := fun _ => 1
  cycle := fun _ => 1
  lowInterval := fun _ => 1
  highInterval := fun _ => 1
  chargeTime := fun _ _ _ => 0
  timeLimit := fun _ _ _ => 0
  existingTime := fun _ _ _ => 0
  plugPower := fun _ => 0
  supply := fun _ => 0
  siteCapital := fun _ => 0
  siteOperating := fun _ => 0
  pointCapital := fun _ => 0
  pointOperating := fun _ => 0
  busCapital := fun _ => 0
  busOperating := fun _ _ => 0
  stationCost := 0
  capitalBudget := 0
  operatingBudget := 0
  linkCost := fun _ _ => 0
def choice : Decision q where
  buses := fun _ _ _ => 1
  remaining := fun _ _ => 0
  opened := fun _ => false
  plugs := fun _ _ => 0
  points := fun _ _ => 0
  station := fun _ => false
  link := fun _ _ => false
  passenger := fun _ => 1
  scenario := fun _ _ _ _ => true
  callAt := fun _ _ _ _ _ => false
  siteUse := fun _ _ _ _ => false
  routePlugs := fun _ _ _ => 0
  byTime := fun _ _ _ => 0
  byBus := fun _ _ _ => 0
  useTime := fun _ _ _ => false
  pickOld := fun _ _ _ => false
  pickBus := fun _ _ _ _ => false
theorem legal : (model q).accepts datum := by
  dsimp only [model,datum,q]
  norm_num [Route,Site,Bus,Plant,Charger,Scen,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem feasible : (model q).feasible datum choice := by
  dsimp only [model,datum,q,choice,routeData,schemes,infrastructure,counts,budgets,
    sumNewStations,conventionalSeats,enabled,bit]
  norm_num [Route,Site,Bus,Plant,Charger,Scen,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
theorem separate : ¬ ∀ p : Parameter, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model q) (b:=submitted q) datum choice legal feasible ?_ (h q)
  rintro ⟨x,hx,obs,_⟩
  change x.1 = choice.toPlan at obs
  have f := hx.1 0 0 0
  norm_num [obs,datum,choice] at f
end FleetEligibility
end
#print axioms FleetEligibility.legal
#print axioms FleetEligibility.feasible
#print axioms FleetEligibility.separate
