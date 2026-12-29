import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped BigOperators

noncomputable section
open WholeReference

-- One private car delivers the sole order. The dedicated vehicle stays idle.
private abbrev testParam : Parameter := ⟨1, 1, 1, 1⟩

private def testInput : Input testParam where
  warehouse := 0
  returnDepot := 0
  destination := fun _ => 0
  personalEnd := fun _ => 0
  ready := fun _ => 0
  due := fun _ => 0
  carReady := fun _ => 0
  carDue := fun _ => 0
  endOfDay := 0
  carCapacity := fun _ => 1
  fleetCapacity := fun _ => 1
  travel := fun _ _ => 0
  carCost := fun _ _ _ => 0
  fleetCost := fun _ _ _ => 0
  toWarehouse := fun _ => 1
  directCost := fun _ => 0
  fixed := fun _ => 0
  detourRate := 1
  orderRate := 0

private def testPlan : Plan testParam where
  privateRoute := fun _ => [0]
  fleetRoute := fun _ => []

private theorem testLegal : legal testInput := by
  exact ⟨zero_le_one, le_rfl, fun _ _ => le_rfl⟩

private theorem testFeasible : feasible testInput testPlan := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine Or.inr ⟨?_, ?_, (0 : ℝ), le_rfl, le_rfl, ?_, ?_⟩
    · simp [testPlan]
    · exact Nat.le_refl 1
    · intro i hi
      exact le_rfl
    · simp only [testPlan, testInput, canFinish, zero_add]
      exact ⟨0, le_rfl, le_rfl, le_rfl, 0, le_rfl,
        le_of_eq (zero_add (0 : ℝ)), le_rfl⟩
  · intro k
    exact Or.inl rfl
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    change (∑ _ : Fin 1, (1 : Nat)) + (∑ _ : Fin 1, (0 : Nat)) = 1
    simp only [Fin.sum_univ_one, Nat.add_zero]

-- The independent warehouse cost is one, while every submitted arc cost is zero.
private theorem testReferenceCost : objective testInput testPlan = 1 := by
  simp [objective, testPlan, testInput, testParam, costAlong, Fin.sum_univ_one]

private theorem testSubmittedCost :
    (submitted testParam).value testInput testPlan = (0 : ℝ) := by
  simp [submitted, testPlan, testInput, testParam, Fin.sum_univ_one, List.foldr]

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly
    (a := WholeReference.model testParam) (b := submitted testParam)
    testInput testPlan testLegal testFeasible ?_ (h testParam)
  rintro ⟨y, _, hy, hv⟩
  change y = testPlan at hy
  subst y
  change (submitted testParam).value testInput testPlan =
    WholeReference.objective testInput testPlan at hv
  exact (zero_ne_one : (0 : ℝ) ≠ 1)
    (testSubmittedCost.symm.trans (hv.trans testReferenceCost))

#print axioms verified
