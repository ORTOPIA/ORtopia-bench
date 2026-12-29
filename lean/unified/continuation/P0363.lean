import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

noncomputable section
open WholeReference
open scoped BigOperators

private theorem twoIndices (P : Fin 2 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 := by
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · intro h i
    refine Fin.cases (motive := P) h.1 ?_ i
    intro j
    refine Fin.cases (motive := fun j : Fin 1 => P j.succ) h.2 ?_ j
    exact fun k => Fin.elim0 k

private theorem oneIndex (P : Fin 1 → Prop) :
    (∀ i, P i) ↔ P 0 := by
  constructor
  · exact fun h => h 0
  · intro h i
    refine Fin.cases (motive := P) h ?_ i
    exact fun k => Fin.elim0 k

private theorem nodeValZero : (0 : Fin 2).val = 0 := rfl
private theorem nodeValOne : (1 : Fin 2).val = 1 := rfl
private theorem periodValZero : (0 : Fin 1).val = 0 := rfl

private def testDims : Parameter := ⟨2, 1, 1⟩

-- Two depots, one vehicle, and one two-unit period with zero travel and night cost.
private def testInput : Input testDims where
  role := fun i => (i.val : ℝ)
  travel := fun _ _ => 0
  energy := fun _ _ => 0
  svc := fun _ => 0
  qty := fun _ => 0
  early := fun _ => 0
  late := fun _ => 2
  cargoCap := 1
  batt := 2
  physical := 2
  delta := 2
  priceBuy := fun _ => 1
  priceSell := fun _ => 1
  night := 0

private def testPlan : Plan testDims where
  arc := fun i j _ => (1 - (i.val : ℝ)) * (j.val : ℝ)
  charge := fun _ _ _ => 0
  sell := fun i _ _ => (i.val : ℝ)
  arrival := fun _ _ => 0
  soc := fun _ _ => 2
  cargo := fun _ _ => 1

private theorem testAccepted : (model testDims).accepts testInput := by
  dsimp only [model]
  simp only [nodeRoles, depots, WholeReference.units, WholeReference.data,
    testInput, testDims, twoIndices, Fin.sum_univ_two,
    nodeValZero, nodeValOne]
  norm_num

private theorem testFeasible :
    (model testDims).feasible testInput testPlan := by
  dsimp only [model]
  simp only [binaryArcs, binaryCharging, domains, once, returnOnce,
    balance, serviceClock, powerClock, windows, initial, energyUpper,
    chargeMax, sellMax, exclusive, beforeCharge, cargoUpper,
    visitedEnergy, departOnce, noLoop, stationOnce, chargeWhenVisited,
    energyExact, cargoExact, prefixCharge, startTime,
    testInput, testPlan, testDims, twoIndices, oneIndex,
    Fin.sum_univ_two, Fin.sum_univ_one,
    nodeValZero, nodeValOne, periodValZero]
  norm_num

private theorem testReferenceValue :
    (model testDims).value testInput testPlan = (-2 : ℝ) := by
  change objective testDims testInput testPlan = (-2 : ℝ)
  simp only [objective, testInput, testPlan, testDims,
    Fin.sum_univ_two, Fin.sum_univ_one, nodeValZero, nodeValOne]
  norm_num

-- Selling at the return depot incurs an extra factor of delta in every submitted lift.
private theorem testSubmittedValue
    (y : (submitted testDims).Raw testInput)
    (hy : (submitted testDims).observe testInput y = testPlan) :
    (submitted testDims).value testInput y = (-4 : ℝ) := by
  dsimp only [submitted] at hy ⊢
  rw [hy]
  simp only [testInput, testPlan, testDims,
    Fin.sum_univ_two, Fin.sum_univ_one, nodeValZero, nodeValOne,
    mul_zero, zero_div, zero_mul, add_zero]
  norm_num

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  have hr : PlanGraph.Reachable (WholeReference.model testDims)
      testInput testPlan (-2 : ℝ) :=
    ⟨testPlan, testFeasible, rfl, testReferenceValue⟩
  obtain ⟨y, _, hp, hv⟩ :=
    ((h testDims).2 testInput testAccepted testPlan (-2 : ℝ)).mp hr
  have bad : (-4 : ℝ) = -2 := (testSubmittedValue y hp).symm.trans hv
  norm_num at bad

#print axioms verified
