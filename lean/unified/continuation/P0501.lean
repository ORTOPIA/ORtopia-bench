import Submission
import WholeReference
import PlanGraph

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  classical
  intro hall
  -- The reference permits an empty scenario space and an artificial constant expectation.
  let p : WholeReference.Parameter := ⟨Empty, 1⟩
  let d : WholeReference.Input p := {
    depotCapacity := 0
    initialDepot := 0
    truckCapacity := 1
    fixedCost := 0
    distanceCost := 0
    salePrice := 0
    supplierHolding := 0
    customerHolding := 0
    lostPenalty := 0
    fleet := 0
    capacity := fun _ => 0
    initialStock := fun _ => 0
    distance := fun _ => 0
    production := fun _ _ => 0
    demand := fun _ _ _ => 0
    expect := fun _ => 1
    averageLimit := fun f => f 0
    hasAverageLimit := fun _ => True
  }
  let x : WholeReference.Plan p := {
    depot := fun _ _ => 0
    sell := fun _ _ => 0
    stock := fun _ _ _ => 0
    ship := fun _ _ _ => 0
    trucks := fun _ _ _ => 0
  }
  have hd : (WholeReference.model p).accepts d :=
    ⟨Nat.zero_lt_succ 0,
      ⟨le_rfl, le_rfl, zero_lt_one⟩,
      fun _ => ⟨le_rfl, le_rfl, le_rfl⟩,
      fun ω => Empty.elim ω⟩
  have hx : (WholeReference.model p).feasible d x :=
    ⟨fun ω => Empty.elim ω,
      fun ω => Empty.elim ω,
      fun ω => Empty.elim ω,
      fun ω => Empty.elim ω,
      fun ω => Empty.elim ω,
      trivial⟩
  refine PlanGraph.refOnly (a := WholeReference.model p) (b := submitted p)
    d x hd hx ?_ (hall p)
  rintro ⟨y, hy, _, hv⟩
  change y.2.2 0 = (1 : ℝ) at hv
  -- Every submitted lift subtracts identical truncated expectations, forcing value zero.
  let f : Nat → ℝ := fun _ => 1
  let B : Prop := ∃ b : ℝ, ∀ n : Nat, f n ≤ b
  have hc : B ∧
      (if B then
        (false, (↑(1 : Nat) : ℝ) * y.2.2 0) =
          (false, sSup (Set.range f) - sSup (Set.range f))
      else
        (false, (↑(1 : Nat) : ℝ) * y.2.2 0) = (true, (0 : ℝ))) :=
    hy.2.2.2.2.1 0
  have he := hc.2
  rw [if_pos hc.1] at he
  have hz := congrArg Prod.snd he
  change (↑(1 : Nat) : ℝ) * y.2.2 0 =
    sSup (Set.range f) - sSup (Set.range f) at hz
  rw [Nat.cast_one, one_mul, hv, sub_self] at hz
  exact one_ne_zero hz

#print axioms verified
