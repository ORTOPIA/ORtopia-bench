import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace YardCounterexample

open WholeReference

noncomputable section

-- One ship and one scenario leave a single yard block unused.
private def par : Parameter where
  ships := 1
  berths := 1
  horizon := 1
  scenarios := 1
  patterns := fun _ => 1

private def datum : Input par where
  duration := fun _ _ => 1
  upper := fun _ _ _ => 0
  lower := fun _ _ _ => 0
  baseArrival := fun _ => 1
  latest := fun _ => 1
  desiredStart := fun _ => 1
  desiredEnd := fun _ => 1
  arrival := fun _ _ => 1
  totalCranes := 1
  gap := 0
  periodLimit := fun _ => 1
  yard := 1
  minimum := fun _ => 0
  blockCapacity := 1
  bigM := 1
  load := fun _ _ => 0
  unload := fun _ _ => 0
  probability := fun _ => 1
  deviationCost := fun _ => 1
  delayCost := fun _ => 1
  dedicatedCost := 1
  ownLoadCost := 1
  sharedLoadCost := 1
  unloadCost := 1
  sharedCost := 1

private def schedule : Plan par where
  berth := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
  pattern := fun _ _ => ⟨0, Nat.zero_lt_succ 0⟩
  start := fun _ _ => ⟨0, Nat.zero_lt_succ 0⟩
  dedicated := fun _ => 0
  early := fun _ => 0
  late := fun _ => 0
  delay := fun _ _ => 0
  usedDedicated := fun _ _ => 0
  shared := fun _ _ => 0
  loadingBranch := fun _ _ => true

private theorem accepted : (model par).accepts datum := by
  refine ⟨fun _ _ => Nat.zero_lt_succ 0, zero_lt_one, zero_le_one,
    fun _ => zero_le_one, ?_⟩
  change (∑ _ : Fin 1, (1 : ℝ)) = 1
  simp

private theorem referenceFeasible : WholeReference.feasible datum schedule := by
  refine ⟨fun _ _ => Nat.le_refl 1,
    fun _ => ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun _ _ => max_le (Nat.le_refl 1) (Nat.le_refl 1),
    ?_, ?_, fun _ => Nat.le_refl 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t b
    change (∑ i : Fin 1,
      if schedule.berth i = b ∧ present datum schedule i w t = true
      then (1 : Nat) else 0) ≤ 1
    rw [Fintype.sum_unique]
    split <;> decide
  · intro w t
    simp [WholeReference.cranes, datum]
  · change (∑ _ : Fin 1, (0 : Nat)) ≤ 1
    simp
  · intro i
    simp [WholeReference.start, WholeReference.finish, datum, schedule]
  · intro i s
    simp [WholeReference.finish, datum, schedule]
  · intro i s
    norm_num [WholeReference.yardRows, datum, schedule]
  · intro s
    norm_num [datum, schedule, Finset.sum_const_zero]

-- The submitted final yard inequality is reversed and excludes every lift.
private theorem noLift :
    ¬ PlanGraph.Reachable (submitted par) datum schedule
      (WholeReference.cost datum schedule) := by
  change ¬ ∃ y : Plan par × (Ship par → (ℝ × Bool) × (ℝ × ℝ)),
    (submitted par).feasible datum y ∧ y.1 = schedule ∧
      (submitted par).value datum y = WholeReference.cost datum schedule
  rintro ⟨⟨q, aux⟩, hf, hq, _⟩
  change q = schedule at hq
  subst q
  have tail10 := hf.2.2.2.2.2.2.2.2.2.2
  have tail20 := tail10.2.2.2.2.2.2.2.2.2.2
  have hcap := tail20.2.2.2.2.2.2
  have bad := hcap ⟨0, Nat.zero_lt_succ 0⟩
  norm_num [datum, schedule, Finset.sum_const_zero] at bad

private theorem failure :
    ¬ PlanGraph.Equivalent (WholeReference.model par) (submitted par) := by
  exact PlanGraph.refOnly
    (a := WholeReference.model par) (b := submitted par)
    datum schedule accepted referenceFeasible noLift

end

end YardCounterexample

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact YardCounterexample.failure (h YardCounterexample.par)

#print axioms verified
