import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

open scoped BigOperators

noncomputable section

private abbrev param41 : WholeReference.Parameter := ⟨1, 1⟩
private abbrev Site41 := Bool ⊕ Fin 1

-- One eligible customer receives and returns one unit by truck. The drone has zero capacity.
private def data41 : WholeReference.Input param41 where
  eligible := fun _ => true
  horizontal := fun _ => 0
  vertical := fun _ => 0
  delivery := fun _ => 1
  pickup := fun _ => 1
  truckService := fun _ => 0
  droneService := fun _ => 0
  speed := 1
  power := 1
  energyCap := 1
  droneCap := 0
  truckCap := 1
  tare := 0
  factor := 0
  swapTime := 0
  bigM := 1
  truckCost := 0
  flightCost := 0
  rigCost := 0

private def edge41 : Site41 → Site41 → Bool
  | .inl false, .inr _ => true
  | .inr _, .inl true => true
  | _, _ => false

private def plan41 : WholeReference.Plan param41 where
  together := fun _ => edge41
  alone := fun _ _ _ => false
  fly := fun _ _ _ => false
  truckServes := fun _ _ => true
  droneServes := fun _ _ => false
  truckArr := fun _ _ => 0
  truckDep := fun _ _ => 0
  droneArr := fun _ _ => 0
  droneDep := fun _ _ => 0
  arcEnergy := fun _ _ _ => 0
  flyingTime := fun _ _ _ => 0
  hover := fun _ _ => 0
  firstDrone := fun _ _ => false
  payload := fun _ _ => 0
  deliveryLoad := fun _ _ => 0
  truckLoad := fun _ _ => 1
  spent := fun _ _ => 0
  position := fun _ _ => 1

private theorem allSites41 (P : Site41 → Prop) :
    (∀ i, P i) ↔ P (.inl false) ∧ P (.inr 0) ∧ P (.inl true) := by
  constructor
  · intro h
    exact ⟨h _, h _, h _⟩
  · intro h i
    cases i with
    | inl b =>
      cases b with
      | false => exact h.1
      | true => exact h.2.2
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      exact h.2.1

private theorem sumSites41 (f : Site41 → ℝ) :
    (∑ i, f i) = f (.inl false) + (f (.inr 0) + f (.inl true)) := by
  have hu : (Finset.univ : Finset Site41) =
      {Sum.inl false, Sum.inr (0 : Fin 1), Sum.inl true} := by
    apply Finset.ext
    rw [allSites41]
    simp
  rw [hu]
  simp

private theorem sumUnit41 (f : Fin 1 → ℝ) :
    (∑ i, f i) = f 0 := by
  apply Finset.sum_eq_single
  · intro i _ h
    exact (h (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def valid41 (i j : Site41) : Prop :=
  i ≠ .inl true ∧ j ≠ .inl false ∧ i ≠ j

private theorem noLoop41 (i j : Fin 1) :
    ¬valid41 (.inr i) (.inr j) := by
  intro h
  have hij : i = j := Subsingleton.elim _ _
  subst j
  exact h.2.2 rfl

private def ride41 (i j : Site41) : ℝ :=
  if edge41 i j then 1 else 0

private def drive41 (i j : Site41) : ℝ :=
  ride41 i j + 0

private def depart41 (i : Site41) : ℝ :=
  ∑ j, drive41 i j

private def arrive41 (j : Site41) : ℝ :=
  ∑ i, drive41 i j

private theorem departExpand41 (i : Site41) :
    depart41 i = drive41 i (.inl false) +
      (drive41 i (.inr 0) + drive41 i (.inl true)) :=
  sumSites41 (fun j => drive41 i j)

private theorem arriveExpand41 (j : Site41) :
    arrive41 j = drive41 (.inl false) j +
      (drive41 (.inr 0) j + drive41 (.inl true) j) :=
  sumSites41 (fun i => drive41 i j)

private theorem rideCustomer41 (j : Fin 1) :
    (∑ i : Site41, ride41 i (.inr j)) = 1 := by
  rw [sumSites41 (fun i => ride41 i (.inr j))]
  norm_num [ride41, edge41]

private def noFlight41 : ℝ :=
  ∑ _i : Site41, (0 : ℝ)

private def eligibleFlow41 : ℝ :=
  ∑ _i : Fin 1, (0 : ℝ)

private def band41 (x y r : ℝ) : Prop :=
  y - r ≤ x ∧ x ≤ y + r

private def work41 : ℝ :=
  (0 : ℝ) * (0 + 0) *
    Classical.epsilon (fun z : ℝ =>
      0 ≤ z ∧ z ^ 2 = ((0 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2)

private def bound41 : ℝ :=
  Classical.epsilon (fun m : ℝ =>
    (∃ i j, valid41 i j ∧ m = work41) ∧
    ∀ i j, valid41 i j → work41 ≤ m)

private theorem boundZero41 : bound41 = 0 := by
  have h : ∃ m : ℝ,
      (∃ i j, valid41 i j ∧ m = work41) ∧
      ∀ i j, valid41 i j → work41 ≤ m := by
    refine ⟨work41, ⟨.inl false, .inl true, ?_, rfl⟩,
      fun _ _ _ => le_rfl⟩
    simp [valid41]
  obtain ⟨_, _, _, he⟩ := (Classical.epsilon_spec h).1
  exact he.trans (by simp [work41])

private theorem accepted41 :
    (WholeReference.model param41).accepts data41 := by
  exact ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_le_one,
    le_rfl, zero_le_one, le_rfl, le_rfl⟩

private theorem feasible41 :
    (WholeReference.model param41).feasible data41 plan41 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    change ∀ i j : Site41, ¬valid41 i j →
      edge41 i j = false ∧ false = false ∧ false = false ∧
      (0 : ℝ) = 0 ∧ (0 : ℝ) = 0
    simp [allSites41, valid41, edge41]
  · intro k
    change depart41 (.inl false) = 1 ∧ arrive41 (.inl true) = 1 ∧
      depart41 (.inl false) = 1 ∧ arrive41 (.inl true) = 1
    simp only [departExpand41, arriveExpand41]
    norm_num [drive41, ride41, edge41]
  · intro i j _ _
    change (∑ _k : Fin 1, (drive41 i j + 0)) ≤ 1
    rw [sumUnit41]
    unfold drive41 ride41
    cases edge41 i j <;> norm_num
  · intro k j
    change arrive41 (.inr j) = 1 ∧ depart41 (.inr j) = 1 ∧
      arrive41 (.inr j) = depart41 (.inr j) ∧
      (true = true → (2 : ℝ) * 0 ≤ noFlight41 + noFlight41) ∧
      noFlight41 ≤ 1 + 0 ∧ noFlight41 ≤ 1 + 0 ∧
      (∀ i : Site41, valid41 i (.inr j) →
        0 + depart41 i - 1 ≤ 0) ∧
      ride41 (.inl false) (.inl true) + 1 ≤ 1 ∧
      (true = true → ride41 (.inl false) (.inl true) + 0 ≤ 1)
    simp only [allSites41, arriveExpand41, departExpand41]
    norm_num [valid41, noFlight41, drive41, ride41, edge41]
  · intro j
    change (∑ _k : Fin 1, ((1 : ℝ) + 0)) = 1 ∧
      (true = false → (∑ _k : Fin 1, (1 : ℝ)) = 1) ∧
      (∑ _k : Fin 1, noFlight41) ≤ 1 ∧
      (∑ _k : Fin 1, noFlight41) ≤ 1
    norm_num [sumUnit41, noFlight41]
  · intro k i j _
    change band41 0 (0 + (|(0 : ℝ) - 0| + |(0 : ℝ) - 0|) / 1)
        (1 * (1 - drive41 i j)) ∧
      band41 0 (0 + 0) (1 * (1 - 0)) ∧
      (0 : ℝ) = 0 / 1 ∧ (0 : ℝ) ≤ 0 ∧
      (0 : ℝ) ≤ 1 * 0 ∧
      work41 - bound41 * (1 - 0) ≤ 0 ∧ (0 : ℝ) ≤ work41
    rw [boundZero41]
    unfold drive41 ride41
    cases edge41 i j <;> norm_num [band41, work41]
  · intro k i
    change (0 : ℝ) + 0 * 1 + 0 * eligibleFlow41 ≤ 0 ∧
      (true = true → band41 0 (0 + 0) (1 * (1 - 0))) ∧
      (0 : ℝ) + 0 - 1 * (3 - noFlight41 - eligibleFlow41 -
        eligibleFlow41) ≤ 0 ∧
      (0 : ℝ) - 1 * (3 - (∑ j, ride41 j (.inr i)) -
        eligibleFlow41 - eligibleFlow41) ≤ 0 ∧
      (0 : ℝ) + 0 * eligibleFlow41 -
        1 * (2 - 1 - eligibleFlow41) ≤ 0 ∧
      (0 : ℝ) + 0 - 1 * (2 - eligibleFlow41 - 1) ≤ 0 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 / 1 * 0 ∧
      (0 : ℝ) - 1 * (1 - 0) ≤ 0 ∧
      (0 : ℝ) ≤ 0 + 1 * 0 ∧
      band41 0 (0 - 0) (1 * (1 - 0)) ∧
      (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ ((1 : ℕ) : ℝ)
    rw [rideCustomer41 i]
    norm_num [band41, eligibleFlow41, noFlight41]
  · intro k
    change ∀ i : Site41, i ≠ .inl true →
      (0 : ℝ) - 1 * (2 - depart41 i - eligibleFlow41) ≤ 0 ∧
      (0 : ℝ) ≤ 1 * (2 - depart41 i - eligibleFlow41) ∧
      band41 0 0 (0 * (2 - depart41 i - eligibleFlow41))
    rw [allSites41]
    simp only [departExpand41]
    norm_num [drive41, ride41, edge41, eligibleFlow41, band41]
  · intro k i j _ _
    change (0 : ℝ) + 0 + 1 * 0 - 1 * (2 - 0 - 0) ≤ 0 ∧
      band41 0 (0 - 1) (1 * (2 - 0 - 0)) ∧
      band41 0 (0 - 1 + 1) (1 * (2 - 0 - 0))
    norm_num [band41]
  · intro k i j _ h
    change valid41 (.inr i) j at h
    cases j with
    | inl b =>
      cases b with
      | false => exact (h.2.1 rfl).elim
      | true =>
        change (0 : ℝ) + 0 + 1 * 0 -
            1 * (2 - 0 - arrive41 (.inl true)) ≤ 1 ∧
          (0 : ℝ) ≤ 0 * (2 - 0 - arrive41 (.inl true))
        rw [arriveExpand41]
        norm_num [drive41, ride41, edge41]
    | inr n => exact (noLoop41 i n h).elim
  · intro k
    change (∑ _i : Fin 1, (1 : ℝ) * 1) +
        (∑ _i : Fin 1, (0 : ℝ) * 1) -
        0 * eligibleFlow41 ≤ 1 ∧
      (1 : ℝ) ≤ 1 * (∑ i : Fin 1, drive41 (.inl false) (.inr i))
    norm_num [sumUnit41, drive41, ride41, edge41]
  · intro k i j _
    refine ⟨?_, ?_, ?_⟩
    · change band41 1 (1 + 1 - 1)
        (1 * (1 + eligibleFlow41 + eligibleFlow41 - drive41 i (.inr j)))
      unfold drive41 ride41
      cases edge41 i (.inr j) <;> norm_num [band41, eligibleFlow41]
    · change band41 1 (1 + 1 - 1 - 0)
        (1 * (2 + eligibleFlow41 - eligibleFlow41 - ride41 i (.inr j)))
      unfold ride41
      cases edge41 i (.inr j) <;> norm_num [band41, eligibleFlow41]
    · intro l _ hl
      exact (noLoop41 l j hl).elim
  · intro k i
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, zero_le_one,
      zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro k i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  · intro k l _
    exact le_rfl

attribute [local instance] Classical.propDecidable

-- Every submitted lift fixes the public delivery loads. Its zero-capacity relaxation forces 1 ≤ 0.
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly
    (a := WholeReference.model param41) (b := submitted param41)
    data41 plan41 accepted41 feasible41 ?_ (h param41)
  rintro ⟨⟨x, aux⟩, hx, hobs, _⟩
  change x = plan41 at hobs
  subst x
  have h6 := hx.2.2.2.2.2
  have h11 := h6.2.2.2.2.2
  have h16 := h11.2.2.2.2.2.1
  have hstep := h16 (0 : Fin 1) (Sum.inl false) (Sum.inr (0 : Fin 1))
    ⟨⟨by simp, by simp, by simp⟩, ⟨(0 : Fin 1), rfl, rfl⟩⟩
  have hload := hstep.2.1
  change |(0 : ℝ) - (0 - (∑ j : Fin 1,
    if (Sum.inr (0 : Fin 1) : Site41) = Sum.inr j then (1 : ℝ) else 0))|
      ≤ (0 : ℝ) * _ at hload
  rw [zero_mul, sumUnit41] at hload
  norm_num at hload

end

#print axioms verified
