import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped BigOperators

namespace DestinationCounterexample
open WholeReference

noncomputable section

private def dims : Parameter := ⟨2, 1, 1, 1, 1⟩

-- One order is entirely lost, with zero transfer time and two equally likely scenarios.
private def datum : Input dims where
  tail := fun _ => (0 : Fin 2)
  head := fun _ => (1 : Fin 2)
  mode := fun _ => (0 : Fin 1)
  road := fun _ => false
  origin := fun _ => (0 : Fin 2)
  destination := fun _ => (1 : Fin 2)
  demand := fun _ => 1
  due := fun _ => 0
  probability := fun _ => 1 / 2
  capacity := fun _ => 1
  vehicleSize := fun _ => 1
  distance := fun _ => 1
  nominalTime := fun _ => 1
  loss := fun _ _ => 0
  slowdown := fun _ _ => 0
  fleetCost := fun _ => 1
  flowCost := fun _ => 1
  consolidationCost := fun _ => 1
  emissions := fun _ => 0
  consolidationEmissions := fun _ => 0
  social := fun _ => 0
  roadExternality := fun _ => 0
  budget := 0
  carbon := 0
  lostCost := 1
  lateCost := 1
  transferCost := 1
  transferEmissions := 0
  transferTime := 0

private def reaction : Response dims where
  flow := fun _ _ => 0
  lost := fun _ => 1
  arrival := fun _ => 0
  delay := fun _ => 0
  used := fun _ _ => false
  recover := fun _ => false
  fleet := fun _ => 0
  allocated := fun _ _ => 0
  transfer := fun _ _ => 1
  consolidate := fun _ => 0

private def witnessPlan : Plan dims where
  vehicles := fun _ => 0
  prepare := fun _ => false
  response := fun _ => reaction

private theorem validInput : (model dims).accepts datum := by
  change legal datum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  · change (∑ _s : Fin 2, (1 / 2 : ℝ)) = 1
    rw [Fin.sum_univ_two]
    norm_num
  · intro e h
    rfl
  · intro k
    change (0 : Fin 2) ≠ 1
    decide

private theorem validPlan : (model dims).feasible datum witnessPlan := by
  change ∀ s : Scenario dims, responseOk datum witnessPlan s
  intro s
  norm_num [responseOk, arrivalBound, bit, witnessPlan, reaction, datum]

-- The reference excludes destination transfers from its count, while every submitted lift forces them to zero.
theorem discrepancy : ¬ PlanGraph.Equivalent (model dims) (submitted dims) := by
  refine PlanGraph.refOnly (a := model dims) (b := submitted dims)
    datum witnessPlan validInput validPlan ?_
  rintro ⟨y, hy, hplan, hcost⟩
  change Plan dims × ℝ at y
  change y.1 = witnessPlan at hplan
  have hzero : ∀ (k : Order dims) (s : Scenario dims),
      (y.1.response s).transfer k (datum.destination k) = 0 :=
    hy.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hplan] at hzero
  have h := hzero (0 : Fin 1) (0 : Fin 2)
  change (1 : Nat) = 0 at h
  exact Nat.one_ne_zero h

end
end DestinationCounterexample

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact DestinationCounterexample.discrepancy (h _)

#print axioms verified
