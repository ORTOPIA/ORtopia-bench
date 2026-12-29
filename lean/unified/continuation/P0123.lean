import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open WholeReference
open scoped BigOperators

noncomputable section

-- One scenario, one minute, two stations, no trains or passengers, and zero capacity.
private def testParam : Parameter :=
  ⟨0, 0, 1, 1, fun _ => 0, 0⟩

private def testInput : Input testParam where
  probability := fun _ => 1
  origin := fun _ _ => 0
  destination := fun _ _ => 0
  arrives := fun _ _ => 0
  riders := fun _ _ => 0
  baseline := fun _ => 0
  adjustmentLow := fun _ => 0
  adjustmentHigh := fun _ => 0
  dwellLow := fun _ _ => 0
  dwellHigh := fun _ _ => 0
  travel := fun _ _ => 0
  acceleration := fun _ _ => 0
  deceleration := fun _ _ => 0
  headway := 0
  directArc := fun _ _ _ => false
  directTime := fun _ _ _ => 0
  capacity := 0
  inventory := fun _ => 0
  inventoryLimit := fun _ => 0
  scheduledCost := fun _ _ => 0
  directCost := fun _ _ _ => 0
  passengerWeight := 0
  operatingWeight := 0
  timeValue := 0
  waitingWeight := 0
  ridingWeight := 0

private def testPlan : Plan testParam where
  shared :=
    { stops := fun _ _ => false
      arrival := fun i => Fin.elim0 i
      departure := fun i => Fin.elim0 i }
  response := fun _ =>
    { consist := fun i => Fin.elim0 i
      direct := fun _ _ _ => none
      service := fun g => Fin.elim0 g }

private theorem testAccepted : (model testParam).accepts testInput := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (1 : Nat)
    exact Nat.zero_lt_succ 0
  · intro w
    change (0 : ℝ) ≤ 1
    exact zero_le_one
  · change (∑ _w : Fin 1, (1 : ℝ)) = 1
    simp
  · intro w g
    exact Fin.elim0 g
  · intro u v t h
    change false = true at h
    cases h

private theorem testFeasible : (model testParam).feasible testInput testPlan := by
  constructor
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro w
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v t h
      change false = true at h
      cases h
    · intro g
      exact Fin.elim0 g
    · intro i
      exact Fin.elim0 i
    · intro u v t
      refine le_trans ?_ (Nat.zero_le _)
      exact le_of_eq (Finset.sum_eq_zero (fun g _ => Fin.elim0 g))
    · intro u v t huv hv
      rw [← huv] at hv
      change u.val + 1 < 1 at hv
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le u.val)) hv)

-- The reference attains the empty plan, while every submitted lift requires positive capacity.
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model testParam) (b := submitted testParam)
    testInput testPlan testAccepted testFeasible ?_ (hall testParam)
  intro hreach
  obtain ⟨y, hy, _, _⟩ := hreach
  have hcap : 1 ≤ (0 : Nat) := hy.2.2.1.2.2.2.2.1
  exact (by decide : ¬ (1 ≤ (0 : Nat))) hcap

end

#print axioms verified
