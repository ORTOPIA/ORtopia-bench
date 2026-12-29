import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

namespace P0174Witness

open WholeReference
open scoped BigOperators

noncomputable section

-- Two robots and two orders, with no shelves, pickers or products.
-- Both orders go to robot 1, but the submission forces order 0 onto robot 0.

def dims : Parameter := ⟨2, 0, 0, 2, 0⟩

def dat : Input dims where
  maxOrders := 2
  demand := fun _ _ => 0
  stock := fun _ _ => 0
  weight := fun _ => 0
  volume := fun _ => 0
  weightMax := 0
  volumeMax := 0
  robotWalk := fun _ _ _ => 0
  pickerWalk := fun _ _ _ => 0
  firstRobotWalk := fun _ _ => 0
  firstPickerWalk := fun _ _ => 0
  handling := 0
  pathM := 0
  serviceOrderM := 0
  robotWalkM := fun _ _ _ => 0
  pickerWalkM := fun _ _ _ => 0
  startM := fun _ => 0
  serviceM := fun _ _ _ => 0
  interchangeableRobots := fun _ _ => false
  interchangeablePickers := fun _ _ => false

def direct : Path 0 where
  arc := fun i j => decide (i.val < j.val)
  order := fun i => i.val

def plan : Plan dims where
  assignment := fun _ => (1 : Fin 2)
  robotVisits := fun _ _ => false
  pickerVisits := fun _ _ => false
  quantity := fun _ _ _ => 0
  item := fun _ _ _ => false
  robotPath := fun _ => direct
  pickerPath := fun _ => direct
  queue := fun _ => ⟨fun _ _ => false, fun _ => 0⟩
  robotArrival := fun _ _ => 0
  pickerArrival := fun _ _ => 0
  pickStart := fun _ _ => 0

theorem nodeCases (i : Node 0) :
    i = WholeReference.first 0 ∨ i = WholeReference.last 0 := by
  have hi : i.val < 2 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · left
    exact Fin.ext h
  · right
    exact Fin.ext h

theorem directOK (visit : Fin 0 → Bool) :
    pathOk direct visit 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change (∑ j : Fin 2, WholeReference.bit
      (direct.arc (WholeReference.first 0) j)) = 1
    rw [Fin.sum_univ_two]
    exact zero_add (1 : ℝ)
  · change (∑ i : Fin 2, WholeReference.bit
      (direct.arc i (WholeReference.last 0))) = 1
    rw [Fin.sum_univ_two]
    exact add_zero (1 : ℝ)
  · intro i
    rcases nodeCases i with h | h
    · subst i
      exact ⟨rfl, rfl, rfl⟩
    · subst i
      exact ⟨rfl, rfl, rfl⟩
  · intro i
    exact Fin.elim0 i
  · intro a b _ ha hb
    have ea := (nodeCases a).resolve_right ha
    have eb := (nodeCases b).resolve_left hb
    subst a
    subst b
    change (↑(0 : Nat) : ℝ) + 1 - 0 * (1 - 1) ≤ (↑(1 : Nat) : ℝ)
    norm_num

theorem accepted : (model dims).accepts dat := by
  refine ⟨?_, le_refl (0 : ℝ), le_refl (0 : ℝ), ?_, ?_, ?_⟩
  · change 0 < (2 : Nat)
    decide
  · exact fun _ _ _ _ => le_refl (0 : ℝ)
  · exact fun _ _ _ _ _ => le_refl (0 : ℝ)
  · exact fun _ _ _ _ _ => le_refl (0 : ℝ)

theorem assignments : assignmentOk dat plan := by
  have emptySum (f : Shelf dims → ℝ) : (∑ s, f s) ≤ 0 := by
    change (∑ s : Fin 0, f s) ≤ 0
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    change (∑ _i : Fin 2, if (1 : Fin 2) = r then (1 : Nat) else 0) ≤ 2
    rw [Fin.sum_univ_two]
    have bound : (if (1 : Fin 2) = r then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact Nat.add_le_add bound bound
  · intro s
    exact Fin.elim0 s
  · intro r s
    exact Fin.elim0 s
  · intro r u
    exact Fin.elim0 u
  · intro s u
    exact Fin.elim0 s
  · intro r
    exact ⟨emptySum _, emptySum _⟩
  · intro a b
    exact Fin.elim0 a
  · intro a b _ h
    change false = true at h
    cases h

theorem scheduled : timing dat plan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j
    refine ⟨le_refl (0 : ℝ), ?_⟩
    intro _
    exact le_of_eq (zero_mul _)
  · intro a j
    exact Fin.elim0 a
  · intro r s
    exact Fin.elim0 s
  · intro a s
    exact Fin.elim0 a
  · intro r s j
    exact Fin.elim0 s
  · intro r s a
    exact Fin.elim0 s
  · intro r q s
    exact Fin.elim0 s

theorem referenceFeasible :
    (model dims).feasible dat (plan, (0 : ℝ)) := by
  refine ⟨assignments, scheduled, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact directOK (plan.robotVisits r)
  · intro a
    exact Fin.elim0 a
  · intro s
    exact Fin.elim0 s
  · intro r
    exact le_refl (0 : ℝ)
  · exact ⟨(0 : Fin 2), rfl⟩

theorem inactive :
    ¬ ∃ k t : Nat, t < 1 ∧ 2 = (k * 2 + 1) * 1 + t := by
  rintro ⟨k, t, ht, he⟩
  omega

theorem separated :
    ¬ PlanGraph.Equivalent (model dims) (submitted dims) := by
  refine PlanGraph.refOnly dat (plan, (0 : ℝ)) accepted referenceFeasible ?_
  rintro ⟨y, hy, he, _⟩
  have hzero := hy.1 (0 : Fin 2) inactive
  change y = plan at he
  have hs := congrArg
    (fun z : Plan dims => (z.assignment (0 : Fin 2)).val) he
  have bad : (1 : Nat) = 0 := hs.symm.trans hzero
  cases bad

end

end P0174Witness

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact P0174Witness.separated (h P0174Witness.dims)

#print axioms verified
