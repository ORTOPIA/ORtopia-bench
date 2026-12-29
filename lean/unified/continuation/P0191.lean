import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

noncomputable section

open WholeReference
open scoped BigOperators

namespace TerminalCase

-- All dimensions are positive. The truck visits nodes 2, 1, 0 with zero travel and service times.
private abbrev dims : Parameter := ⟨1, 1, 1, 1⟩

private def sample : Input dims where
  customerNode := fun _ => 1
  depot := 2
  terminal := 0
  truckOnly := fun _ => true
  roadTime := fun _ _ => 0
  droneTime := fun _ _ _ _ => 0
  endurance := fun _ _ _ _ => 0
  truckService := fun _ => 0
  droneService := fun _ => 0
  launch := fun _ => 0
  recover := fun _ => 0
  bigM := 0

private def tour : Plan dims where
  atNode := fun s => if s.val = 0 then 2 else if s.val = 1 then 1 else 0
  fly := fun _ _ _ => false
  precedes := fun _ _ _ => false
  truckArrival := fun _ => 0
  truckDeparture := fun _ => 0
  droneArrival := fun _ => 0
  droneDeparture := fun _ => 0
  serviceStart := fun _ => 0
  serviceEnd := fun _ => 0
  completion := 0

private theorem sameCustomer (i j : Customer dims) : i = j :=
  @Subsingleton.elim (Fin 1) _ i j

private theorem accepted : (model dims).accepts sample := by
  refine ⟨?_, ?_, ?_⟩
  · change (2 : Fin 4) ≠ 0
    decide
  · intro i j _
    exact sameCustomer i j
  · intro i
    change (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 0
    decide

private theorem visitFormula (n : Node dims) :
    visits tour n =
      (if (2 : Node dims) = n then (1 : ℝ) else 0) +
      ((if (1 : Node dims) = n then (1 : ℝ) else 0) +
       (if (0 : Node dims) = n then (1 : ℝ) else 0)) := by
  change (∑ s : Fin 3, atPlace tour n s) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private theorem customerVisit (i : Customer dims) :
    visits tour (sample.customerNode i) = 1 := by
  change visits tour (1 : Node dims) = 1
  rw [visitFormula, if_neg (show (2 : Node dims) ≠ 1 by decide),
    if_pos rfl, if_neg (show (0 : Node dims) ≠ 1 by decide),
    add_zero, zero_add]

private theorem visitBound (n : Node dims) (hn : n ≠ sample.terminal) :
    visits tour n ≤ 1 := by
  change n ≠ (0 : Node dims) at hn
  rw [visitFormula, if_neg (Ne.symm hn), add_zero]
  by_cases h : (2 : Node dims) = n
  · subst n
    apply le_of_eq
    rw [if_pos (show (2 : Node dims) = 2 from rfl),
      if_neg (show (1 : Node dims) ≠ 2 by decide), add_zero]
  · rw [if_neg h, zero_add]
    split
    · exact le_rfl
    · exact zero_le_one

private theorem beforeTerminal (s : Fin 2) :
    tour.atNode s.castSucc ≠ sample.terminal := by
  refine Fin.cases
    (motive := fun t : Fin 2 => tour.atNode t.castSucc ≠ sample.terminal)
    ?_ (fun t => ?_) s
  · change (2 : Fin 4) ≠ 0
    decide
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    change (1 : Fin 4) ≠ 0
    decide

private theorem intervals (s : Interval dims) :
    intervalOk sample tour s := by
  refine ⟨fun h => (beforeTerminal s h).elim, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp [sample, tour]
  · intro i
    simp [sample, tour]
  · intro i j u
    simp [sample, tour]
  · intro i k j
    simp [sample, tour]

private theorem ordering (s : Pos dims) (i j : Customer dims) :
    orderAt sample tour s i j := by
  have hn : ¬ j < i := fun h => (ne_of_lt h) (sameCustomer j i)
  simp [orderAt, sample, tour, hn]

private theorem feasibleTour : WholeReference.feasible sample tour := by
  refine ⟨rfl, rfl, rfl, visitBound, le_rfl, le_rfl, ?_, ?_,
    intervals, fun _ => ⟨le_rfl, le_rfl⟩, ?_, ordering⟩
  · intro i
    refine ⟨?_, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
    · simp [sample, tour]
    · rw [customerVisit i]
      simp [jobs, bit, tour]
  · intro u s
    simp [bit, tour, zero_le_one]
  · intro i
    simp [sample, tour]

-- Every submitted lift bounds the observed depot index by the terminal index, forcing 2 ≤ 0.
private theorem unreachable :
    ¬ PlanGraph.Reachable (submitted dims) sample tour tour.completion := by
  intro h
  obtain ⟨y, hy, he, _⟩ := h
  have hb : ∀ s : Pos dims,
      (Plan.atNode ((submitted dims).observe sample y) s).val ≤
        sample.terminal.val := by
    exact hy.1.1
  rw [he] at hb
  exact (show ¬ (2 : Nat) ≤ 0 by decide) (hb 0)

private theorem discrepancy :
    ¬ PlanGraph.Equivalent (WholeReference.model dims) (submitted dims) := by
  exact PlanGraph.refOnly
    (a := WholeReference.model dims) (b := submitted dims)
    sample tour accepted feasibleTour unreachable

end TerminalCase

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact TerminalCase.discrepancy (h TerminalCase.dims)

#print axioms verified
