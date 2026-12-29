import Predicates
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open WholeReference
open scoped BigOperators

section

private theorem dispatchMaskValue (q : Prop) [Decidable q] (r : ℝ) :
    (if q then (1 : ℝ) else 0) * r = (if q then r else 0) := by
  by_cases h : q
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

private theorem dispatchMaskCost (q : Prop) [Decidable q] (c r : ℝ) :
    ((if q then (1 : ℝ) else 0) * c) * r =
      (if q then c * r else 0) := by
  rw [mul_assoc, dispatchMaskValue]

-- Each incidence sum selects exactly the angle at its line endpoint.
private theorem dispatchSelectAngle {n : Nat} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * f j) = f i := by
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, one_mul]
  · intro j _ hji
    rw [if_neg (Ne.symm hji), zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem dispatchMagnitude (t : ℝ) :
    0 - min t (0 - t) = |t| := by
  simp only [zero_sub]
  rcases le_total 0 t with h | h
  · have ht : -t ≤ t := by linarith
    rw [min_eq_right ht, neg_neg, abs_of_nonneg h]
  · have ht : t ≤ -t := by linarith
    rw [min_eq_left ht, abs_of_nonpos h]

private theorem dispatchGapBounds (g w : ℝ) :
    (g ≤ w ∧ 0 - g ≤ w) ↔ (0 ≤ g + w ∧ g - w ≤ 0) := by
  constructor
  · rintro ⟨hu, hl⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    constructor <;> linarith

private theorem dispatchFlowBounds (f n e : ℝ) :
    (f ≤ n + e ∧ f ≥ 0 - (n + e)) ↔
      (f - e ≤ n ∧ 0 - n ≤ f + e) := by
  constructor
  · rintro ⟨hu, hl⟩
    constructor <;> linarith
  · rintro ⟨hu, hl⟩
    constructor <;> linarith

private theorem dispatchBinary (b : Bool) :
    (if b = true then (1 : ℝ) else 0) = 0 ∨
    (if b = true then (1 : ℝ) else 0) = 1 := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem dispatchDistributeCost {n : Nat} (c : ℝ) (f : Fin n → ℝ) :
    c * (∑ i, f i) = ∑ i, c * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    rw [ih (fun i => f i.castSucc)]
    symm
    rw [Fin.sum_univ_castSucc]

private theorem dispatchBalanceEquiv (p : Parameter) (d : Input p) (x : Plan p) :
    sub2 p d x ↔ gold1 p d x := by
  simp only [sub2, gold1, dispatchMaskValue]

private theorem dispatchGapEquiv (p : Parameter) (d : Input p) (x : Plan p) :
    sub5 p d x ↔ (gold4 p d x ∧ gold5 p d x) := by
  simp only [sub5, gold4, gold5, dispatchSelectAngle, dispatchMagnitude,
    dispatchGapBounds, forall_and]

private theorem dispatchFlowEquiv (p : Parameter) (d : Input p) (x : Plan p) :
    sub8 p d x ↔ (gold9 p d x ∧ gold10 p d x) := by
  simp only [sub8, gold9, gold10, dispatchFlowBounds, forall_and]

private theorem dispatchFeasibleEquiv (p : Parameter) (d : Input p) (x : Plan p) :
    (gradingModel p).feasible d x ↔ actual_constraint p d x := by
  refine (cover_constraint p d x).trans ?_
  constructor
  · rintro ⟨angles, balance, limits, avail, lower, upper, gen, up, down,
      pos, neg, power, shed⟩
    exact ⟨angles, shed, (dispatchBalanceEquiv p d x).mpr balance,
      fun l => ⟨dispatchBinary (x.closed l), dispatchBinary (x.overloaded l),
        avail l⟩,
      limits, (dispatchGapEquiv p d x).mpr ⟨lower, upper⟩,
      fun g => ⟨power g, gen g⟩,
      fun g => ⟨up g, down g⟩,
      (dispatchFlowEquiv p d x).mpr ⟨pos, neg⟩⟩
  · rintro ⟨angles, shed, balance, flags, limits, gap, gen, ramp, thermal⟩
    obtain ⟨lower, upper⟩ := (dispatchGapEquiv p d x).mp gap
    obtain ⟨pos, neg⟩ := (dispatchFlowEquiv p d x).mp thermal
    exact ⟨angles, (dispatchBalanceEquiv p d x).mp balance,
      limits, fun l => (flags l).2.2, lower, upper,
      fun g => (gen g).2,
      fun g => (ramp g).1,
      fun g => (ramp g).2,
      pos, neg, fun g => (gen g).1, shed⟩

private theorem dispatchObjectiveEq (p : Parameter) (d : Input p) (x : Plan p) :
    actual_objective p d x = (gradingModel p).value d x := by
  refine Eq.trans ?_ (cover_objective p d x).symm
  simp only [actual_objective, sub9, gold13, dispatchMaskCost,
    dispatchDistributeCost]

end

-- The identity transfer preserves the entire public plan and its exact cost for every input.
theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (dispatchFeasibleEquiv p d x).mp hx, rfl,
      dispatchObjectiveEq p d x⟩
  · intro d hd x hx
    exact ⟨x, (dispatchFeasibleEquiv p d x).mpr hx, rfl,
      (dispatchObjectiveEq p d x).symm⟩

#print axioms verified
