import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

noncomputable section
open WholeReference

-- One vehicle, one station, no requests or price periods, and unit big-M.
private abbrev dims55 : Parameter := ⟨0, 1, 1, 1, 1, 0⟩

private def data55 : Input dims55 where
  fromDepot := fun _ => ⟨0, by decide⟩
  toDepot := fun _ => ⟨0, by decide⟩
  physicalStation := fun _ => 0
  distance := fun _ _ => 0
  transit := fun _ _ => 0
  consumption := fun _ _ => 0
  loadChange := fun _ => 0
  early := fun _ => 0
  late := fun _ => 0
  service := fun _ => 0
  direct := fun _ => 0
  rideLimit := fun _ => 0
  priceBoundary := fun _ => 0
  slope := fun _ => 0
  intercept := fun _ => 0
  distanceRate := 0
  rideRate := fun _ => 0
  chargeRate := 0
  capacity := 0
  batteryCapacity := 0
  initialBattery := fun _ => 0
  reserve := fun _ => 0
  bigM := 1

private def plan55 : Plan dims55 where
  drive := fun _ _ _ => false
  time := fun _ _ => 0
  load := fun _ _ => 0
  battery := fun _ _ => 0
  excessRide := fun _ => 0
  charging := fun _ _ b => if b then 2 else 0
  period := fun _ _ _ _ => false
  contribution := fun _ _ _ _ => 0

private theorem accepted55 : (model dims55).accepts data55 := by
  refine ⟨?_, le_rfl, le_rfl, fun _ => rfl, ?_, ?_⟩
  · change (0 : ℝ) < 1
    exact zero_lt_one
  · intro m
    exact Fin.elim0 m
  · intro m
    exact Fin.elim0 m

private theorem feasible55 : (submitted dims55).feasible data55 plan55 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ => rfl⟩
  · intro k i
    simp [plan55]
  · intro k c e _
    simp [plan55]
  · intro k i _
    simp [plan55]
  · intro r
    exact Fin.elim0 r
  · intro k c
    norm_num [plan55]
  · intro k
    norm_num [plan55]
  · intro r
    exact Fin.elim0 r
  · intro k i j _
    norm_num [plan55, data55]
  · intro k i j _
    norm_num [plan55, data55]
  · intro k c
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    refine ⟨le_rfl, htwo, ?_, htwo, ?_⟩
    · change (0 : ℝ) ≥ 0 + 0
      norm_num
    · intro j _
      norm_num [plan55, data55]
  · intro k c edge
    simp [plan55]
  · intro k c edge m
    exact Fin.elim0 m
  · intro k c edge m
    exact Fin.elim0 m
  · intro k c
    simp [plan55]
  · intro k i j _
    norm_num [plan55, data55]
  · intro k c
    constructor
    · norm_num [plan55, data55]
    · intro j _
      norm_num [plan55, data55]
  · intro k
    exact ⟨rfl, le_rfl⟩

-- The submission bounds charging start by 1, but the reference bounds finish by 1.
private theorem impossible55 : ¬ (model dims55).feasible data55 plan55 := by
  intro h
  have hstop :=
    (h.2.2.1 ⟨0, by decide⟩ ⟨0, by decide⟩).2.2.2.1
  have hlim := hstop
    (Sum.inr (Sum.inr (Sum.inr ⟨0, by decide⟩)))
    (by decide) rfl
  change (2 : ℝ) ≤ 0 - 0 + 1 * (1 - 0) at hlim
  norm_num at hlim

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a := model dims55) (b := submitted dims55)
    data55 plan55 accepted55 feasible55 ?_ (hall dims55)
  rintro ⟨x, hx, hobs, _⟩
  change x = plan55 at hobs
  subst x
  exact impossible55 hx

end

#print axioms verified
