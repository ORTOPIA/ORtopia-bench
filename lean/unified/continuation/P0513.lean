import Submission
import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Exp

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hall
  let p : WholeReference.Parameter := ⟨Unit, Unit, Unit⟩
  -- The reference accepts this artificial input with identically zero discounts and expectations.
  let d : WholeReference.Input p :=
    { baseRate := 0
      fullRate := 1
      reward := 0
      rate := 1
      rho := 1
      effortCost := 0
      full := fun _ => 1
      predictable := fun _ => True
      adapted := fun _ => True
      decomposes := fun _ => True
      stopping := fun _ => True
      flow := fun _ _ => 0
      impulse := fun _ _ => 0
      discount := fun _ _ => 0
      discountedEvents := fun _ _ _ => 0
      discountedPayments := fun _ _ _ _ => 0
      discountedWork := fun _ _ _ _ => 0
      expect := fun _ _ => 0 }
  let x : WholeReference.Plan p :=
    { paid := fun _ => 0
      termination := fun _ => () }
  have hd : (WholeReference.model p).accepts d := by
    exact ⟨le_refl (0 : ℝ), zero_lt_one, zero_lt_one, le_refl (1 : ℝ),
      le_refl (0 : ℝ), le_of_eq (zero_div (1 - 0 : ℝ)), fun _ => rfl⟩
  have hx : (WholeReference.model p).feasible d x := by
    exact ⟨True.intro, True.intro, True.intro,
      fun _ => ⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩,
      fun _ _ => le_refl (0 : ℝ)⟩
  refine PlanGraph.refOnly (a := WholeReference.model p) (b := submitted p)
    d x hd hx ?_ (hall p)
  -- Every submitted lift requires a strictly positive exponential discount at time zero.
  rintro ⟨y, hy, _, _⟩
  obtain ⟨f, g, hc, _⟩ := hy
  have he : (0 : ℝ) = Real.exp (-(1 * max (0 : ℝ) 0)) :=
    hc.1 (0 : ℝ)
  exact (ne_of_gt (Real.exp_pos _)) he.symm

#print axioms verified
