import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

open scoped BigOperators

noncomputable section

namespace CraneFlagCounterexample

open WholeReference

private def cfg : Parameter where
  ships := 1
  berths := 1
  hours := 1
  maxCranes := 1
  owners := 1
  legs := fun _ => 1

-- The ship has zero containers, a fixed sailing speed, and no allowed crane.
private def dat : Input cfg where
  company := fun _ => (0 : Fin 1)
  containers := fun _ => 0
  length := fun _ => 1
  quayLength := fun _ => 1
  handlingRate := 1
  allowed := fun _ _ => false
  due := fun _ => 0
  delayPrice := fun _ => 1
  eta := fun _ => 0
  shoreReady := fun _ => false
  scrubber := fun _ => false
  shoreAvailable := fun _ => false
  distance := fun _ _ => 1
  fuelPrice := fun _ _ => 1
  mainFuel := fun _ _ => 1
  auxFuel := fun _ _ => 0
  referenceSpeed := fun _ _ => 1
  minSpeed := fun _ _ => 1
  maxSpeed := fun _ _ => 1
  scaleSpeed := fun _ => 1
  portFuelRate := fun _ => 1
  electricPower := fun _ => 1
  tariff := fun _ => 1
  baseFee := fun _ => 1
  discount := 1
  threshold := 1

private def dock : PortPlan cfg where
  berth := fun _ => (0 : Fin 1)
  start := fun _ => 0
  finish := fun _ => 1
  crane := fun _ _ _ => true
  marker := fun _ _ _ => true

private def chosen (i : Ship cfg) : Response cfg i where
  speed := fun _ => 1
  powerHour := fun _ => false

private def witness : Plan cfg where
  port := dock
  response := chosen

private theorem valid : legal dat := by
  refine ⟨?_, ?_⟩
  · intro i
    exact zero_lt_one
  · intro i g
    exact ⟨zero_lt_one, zero_lt_one, zero_lt_one, le_rfl,
      zero_lt_one, zero_lt_one, le_rfl⟩

private theorem oneIndex (i : Fin 1) : i = 0 := by
  exact Fin.cases (motive := fun j : Fin 1 => j = 0)
    rfl (fun j => Fin.elim0 j) i

-- The reference ignores disallowed crane flags in both workload sums.
private theorem noHours (i : Ship cfg) (t : Hour cfg) :
    craneHours dat dock i t = 0 := by
  simp [craneHours, dat]

private theorem noCranes (i : Ship cfg) (t : Hour cfg) :
    cranes dat dock i t = 0 := by
  simp [cranes, dat]

private theorem portValid : portOk dat dock := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨le_rfl, zero_le_one, ?_, ?_, ?_⟩
    · change (1 : ℝ) ≤ ((1 : ℕ) : ℝ)
      norm_num
    · change (∑ _t : Fin 1, ∑ _b : Fin 1, (1 : ℝ)) = 1
      simp only [Fin.sum_univ_one]
    · intro t b _
      exact (oneIndex b).symm
  · intro i b
    change (1 : ℝ) * (∑ _t : Fin 1, (1 : ℝ)) ≤ 1
    simp only [Fin.sum_univ_one, one_mul, le_refl]
  · intro t b
    change (∑ _i : Fin 1, (1 : ℝ)) ≤ 1
    simp only [Fin.sum_univ_one, le_refl]
  · intro t q
    change (∑ _i : Fin 1, (1 : ℝ)) ≤ 1
    simp only [Fin.sum_univ_one, le_refl]
  · intro t
    simp only [noCranes, Finset.sum_const_zero]
    exact Nat.cast_nonneg _
  · intro i
    simp only [noHours, noCranes, Finset.sum_const_zero, add_zero, mul_zero]
    exact ⟨zero_le_one, rfl⟩
  · intro i t
    simp only [noHours, mul_zero, sub_zero, mul_one, zero_add]
    exact ⟨zero_le_one, Nat.cast_nonneg _⟩
  · intro i j b s t hne _
    exact (hne ((oneIndex i).trans (oneIndex j).symm)).elim

private theorem shoreZero (i : Ship cfg) (y : Response cfg i) (t : Hour cfg) :
    shoreHour dat dock i y t = 0 := by
  simp [shoreHour, dat]

private theorem arrivalZero (i : Ship cfg) :
    arrival dat i (chosen i) = 0 := by
  simp [arrival, dat, chosen]

private theorem chosenValid (i : Ship cfg) :
    responseOk dat dock i (chosen i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    exact ⟨le_rfl, le_rfl⟩
  · exact le_of_eq (arrivalZero i).symm
  · exact le_of_eq (arrivalZero i)
  · simp only [shoreZero, Finset.sum_const_zero]
    change (0 : ℝ) ≤ 1 - 0
    exact sub_nonneg.mpr zero_le_one

private theorem sameCost (i : Ship cfg) (y : Response cfg i)
    (hy : responseOk dat dock i y) :
    companyCost dat dock i (chosen i) = companyCost dat dock i y := by
  have hs : (chosen i).speed = y.speed := by
    funext g
    exact le_antisymm (hy.1 g).1 (hy.1 g).2
  simp only [companyCost, arrival, shoreZero, hs]

private theorem referenceFeasible : feasible dat witness := by
  refine ⟨portValid, chosenValid, ?_⟩
  intro r alternative ha
  apply le_of_eq
  unfold ownerBill
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : dat.company i = r
  · simp only [if_pos h]
    exact sameCost i (alternative i) (ha i h)
  · simp only [if_neg h]

private theorem submittedImpossible
    (h : (_root_.submitted cfg).feasible dat witness) : False := by
  have allowedFlag := h.2.2.2.2.2.2.1
  have he : false = true :=
    allowedFlag (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) rfl
  cases he

private theorem fails :
    ¬ PlanGraph.Equivalent (model cfg) (_root_.submitted cfg) := by
  refine PlanGraph.refOnly (a := model cfg) (b := _root_.submitted cfg)
    dat witness valid referenceFeasible ?_
  rintro ⟨y, hy, hp, hv⟩
  change y = witness at hp
  subst y
  exact submittedImpossible hy

end CraneFlagCounterexample

end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact CraneFlagCounterexample.fails
    (h CraneFlagCounterexample.cfg)

#print axioms verified
