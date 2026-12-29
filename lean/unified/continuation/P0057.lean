import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 800000
set_option linter.unusedVariables false

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  -- One period with a strictly increasing MW grid and constant negative cost.
  let p : WholeReference.Parameter := ⟨1, fun _ => 1⟩
  let d : WholeReference.Input p :=
    { prevOn := false
      initialOutput := 0
      upTime := 0
      downTime := 0
      low := 0
      high := 0
      normalRamp := 0
      switchRamp := 0
      fuelLimit := 0
      length := 1
      startupCost := 0
      shutdownCost := 0
      fixedCost := fun _ => 0
      price := fun _ => 0
      breakMW := fun _ j => (j.val : ℝ)
      breakCost := fun _ _ => -1 }
  let x : WholeReference.Decision p :=
    { online := fun _ => false
      startup := fun _ => false
      output := fun _ => 0 }
  have hd : (WholeReference.model p).accepts d := by
    refine ⟨zero_lt_one, ?_⟩
    intro t
    refine ⟨Nat.zero_lt_succ 0, ?_⟩
    intro k
    change (k.val : ℝ) < ((k.val + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_add_of_pos_right _ zero_lt_one
  have hx : (submitted p).feasible d x := by
    simp [submitted, d, x]
  intro hall
  refine PlanGraph.candOnly (a := WholeReference.model p) (b := submitted p)
    d x hd hx ?_ (hall p)
  -- Every reference lift forces production cost to be -1, violating nonnegativity.
  rintro ⟨r, hr, _, _⟩
  let t : WholeReference.T p := ⟨0, Nat.zero_lt_succ 0⟩
  have ht := hr.2 t
  obtain ⟨_, _, _, _, _, _, _, _, hnonneg, y, hg, he⟩ := ht
  obtain ⟨k, u, _, _, _, hy⟩ := hg
  rw [he, hy] at hnonneg
  change 0 ≤ (1 : ℝ) * ((1 - u) * (-1) + u * (-1)) at hnonneg
  linarith only [hnonneg]

#print axioms verified
