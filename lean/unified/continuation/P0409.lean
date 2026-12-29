import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open scoped BigOperators

-- One demand period with zero demand and one idle vehicle at each depot.
private noncomputable def testInput : WholeReference.Input 1 where
  capacity := fun _ => 1
  running := fun _ => 1
  turnaround := 1
  deadhead := fun _ => 1
  headwaySeconds := fun _ => 60
  first := fun _ => 0
  pastLast := fun _ => 1
  target := fun _ _ => 0
  fleetWeight := 1
  timetableWeight := 1

private noncomputable def testPlan : WholeReference.Plan 1 where
  useArc := fun _ _ _ => false
  fleet := fun _ => 1
  allocation := fun _ _ => 0
  errorAmount := fun _ _ _ => 0

private theorem idleCount (l : WholeReference.Line)
    (f : WholeReference.Arc → WholeReference.Minute → Prop) :
    WholeReference.count testPlan l f = 0 := by
  simp [WholeReference.count, testPlan]

private theorem testAccepted :
    (WholeReference.model 1).accepts testInput := by
  norm_num [WholeReference.model, testInput]

private theorem testFeasible :
    WholeReference.feasible testInput testPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l a t h
    change false = true at h
    cases h
  · intro k
    simp [testPlan, testInput]
  · exact le_rfl
  · intro k l t ht
    simp only [WholeReference.departed, WholeReference.returned, idleCount]
    exact Nat.zero_le _
  · intro k l
    simp only [WholeReference.departed, WholeReference.returned, idleCount]
  · intro l n t
    exact (idleCount l _).trans (idleCount l _).symm
  · intro l i t
    simp [WholeReference.headway, idleCount]
  · intro l i k
    simp only [WholeReference.deviation, idleCount]
    simp [testInput, testPlan]

-- Identity observations force the same fleet, whose costs are 10 and 100000.
private theorem testNotReachable :
    ¬ PlanGraph.Reachable (submitted 1) testInput testPlan
      ((WholeReference.model 1).value testInput testPlan) := by
  rintro ⟨y, _, hy, hv⟩
  change y = testPlan at hy
  subst y
  change
    (1 : ℝ) * (∑ _k : Fin 2, (5 : ℝ) * ((1 : ℕ) : ℝ)) +
      (1 : ℝ) * (∑ _l : Fin 2, ∑ _i : Fin 2, ∑ _k : Fin 1, (0 : ℝ)) =
    (1 : ℝ) * (∑ _k : Fin 2, (50000 : ℝ) * ((1 : ℕ) : ℝ)) +
      (1 : ℝ) * (∑ _l : Fin 2, ∑ _k : Fin 1, ∑ _i : Fin 2, (0 : ℝ)) at hv
  norm_num [Fin.sum_univ_two, Finset.sum_const_zero] at hv

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact PlanGraph.refOnly
    (a := WholeReference.model 1) (b := submitted 1)
    testInput testPlan testAccepted testFeasible testNotReachable (h 1)

#print axioms verified
