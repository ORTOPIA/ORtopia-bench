import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 3000000
set_option linter.unusedVariables false

open scoped BigOperators

noncomputable section

-- A single root with one segment permits a negative cost breakpoint at zero power.
private abbrev p13Size : WholeReference.Parameter := ⟨1, 1, 1⟩

private def p13Input : WholeReference.Input p13Size where
  period := fun _ => 0
  parent := fun _ => none
  probability := fun _ => 1
  delta := 1
  aheadPrice := fun _ => 0
  realtimePrice := fun _ => 0
  wind := fun _ => 0
  startup := 0
  shutdown := 0
  chargeCost := 0
  dischargeCost := 0
  minUp := 1
  minDown := 1
  minOutput := 0
  maxOutput := 1
  runningRamp := 1
  switchingRamp := 1
  chargeEfficiency := 1
  dischargeEfficiency := 1
  maxCharge := 0
  maxDischarge := 0
  minStorage := 0
  maxStorage := 0
  terminalStorage := none
  initialOn := false
  initialOutput := 0
  powerBreak := fun j => if j.val = 0 then 0 else 1
  costBreak := fun _ => -1

private def p13Plan : WholeReference.Plan p13Size where
  ahead := fun _ => 0
  realtime := fun _ => 0
  online := fun _ => false
  start := fun _ => false
  output := fun _ => 0
  fuelCost := fun _ => -1
  charge := fun _ => 0
  discharge := fun _ => 0
  storage := fun _ => 0

private def p13Lift :
    WholeReference.Plan p13Size × (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 1 → Bool) :=
  (p13Plan, (fun _ j => if j.val = 0 then 1 else 0), fun _ _ => true)

private theorem p13Accepted :
    (WholeReference.model p13Size).accepts p13Input := by
  refine ⟨by decide, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have hm : m = (0 : Fin 1) := Subsingleton.elim _ _
    subst m
    change (0 : ℝ) < 1
    exact zero_lt_one
  · intro i
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, zero_le_one⟩
  · intro i j h
    change (none : Option (Fin 1)) = some i at h
    cases h
  · norm_num [p13Input, p13Size, WholeReference.N, Fin.sum_univ_one]
  · intro i h
    apply False.elim
    apply h
    change ∀ j : Fin 1, p13Input.parent j ≠ some i
    intro j hj
    change (none : Option (Fin 1)) = some i at hj
    cases hj

private theorem p13Feasible :
    (submitted p13Size).feasible p13Input p13Lift := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    norm_num [p13Lift, p13Plan, p13Input, p13Size, Fin.sum_univ_one]
  · intro i
    norm_num [p13Lift, p13Plan, p13Input, p13Size, Fin.sum_univ_one]
  · intro i j
    constructor
    · intro _
      norm_num [p13Lift, p13Plan]
    · intro _
      norm_num [p13Lift, p13Plan, p13Input, p13Size, Fin.sum_univ_one]
  · intro i
    norm_num [p13Lift, p13Plan, p13Input]
  · intro i
    norm_num [p13Lift, p13Plan, p13Input, p13Size, Fin.sum_univ_one]
  · intro i _
    refine ⟨fun _ => le_rfl, ?_⟩
    intro bound hb
    change (none : Option ℝ) = some bound at hb
    cases hb
  · intro t
    exact le_rfl
  · intro i
    norm_num [p13Lift, p13Plan, p13Input, p13Size, WholeReference.T,
      Fin.sum_univ_one]
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [p13Lift, p13Size, Fin.sum_univ_one]
    · rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num [p13Lift, p13Size]
    · intro j
      norm_num [p13Lift]
    · intro j
      have hcases : ∀ k : Fin 2, k = 0 ∨ k = Fin.succ (0 : Fin 1) := by
        decide
      rcases hcases j with hj | hj
      · subst j
        norm_num [p13Lift, p13Size, Fin.sum_univ_one]
      · subst j
        norm_num [p13Lift, p13Size, Fin.sum_univ_one]
  · intro i
    constructor
    · rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num [p13Lift, p13Plan, p13Input, p13Size]
    · rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      norm_num [p13Lift, p13Plan, p13Input, p13Size]

-- Every reference lift must have nonnegative fuel cost in its observed plan.
private theorem p13FuelNonneg (y : WholeReference.Plan p13Size)
    (hy : (WholeReference.model p13Size).feasible p13Input y) :
    0 ≤ y.fuelCost 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hf⟩ := hy.2 (0 : Fin 1)
  exact hf

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.candOnly
    (a := WholeReference.model p13Size) (b := submitted p13Size)
    p13Input p13Lift p13Accepted p13Feasible ?_ (h p13Size)
  rintro ⟨y, hy, hp, _⟩
  change y = p13Plan at hp
  have hn := p13FuelNonneg y hy
  rw [hp] at hn
  norm_num [p13Plan] at hn

#print axioms verified
