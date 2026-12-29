import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace TransitWitness

open WholeReference
open scoped BigOperators

noncomputable section

private def cfg : Parameter := ⟨1, 1, 0, 1⟩

-- One idle bus serves one new group on a two-stop route.
private def sampleInput : Input cfg where
  state := fun _ => .idle
  position := fun _ => 0
  history := fun _ _ => 0
  remaining := fun _ => 0
  distance := fun _ => 1
  slow := fun _ => 1
  fast := fun _ => 1
  capacity := fun _ => 1
  cost := fun _ => 1
  origin := fun _ => ⟨0, by decide⟩
  destination := fun _ => ⟨1, by decide⟩
  size := fun _ => 1
  onboard := fun _ => none
  historicalPickup := fun _ => 0
  requested := fun _ => 0
  now := 0
  boardTime := 1
  exitTime := 1
  turnaround := 0
  maxDwell := 1
  window := 5
  bigM := 2
  waitWeight := 1
  rideWeight := 1
  tripWeight := 1

private def runPlan : Plan cfg where
  active := fun _ _ => true
  assign := fun _ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  arrive := fun _ _ i => if i.val = 0 then 0 else 2
  depart := fun _ _ i => if i.val = 0 then 1 else 3
  load := fun _ _ i => if i.val = 0 then 1 else 0
  dwell := fun _ _ _ => 1
  pickup := fun _ => 1
  dropoff := fun _ => 2
  waitBound := 1

private theorem allOne (P : Fin 1 → Prop) :
    (∀ i, P i) ↔ P 0 := by
  constructor
  · exact fun h => h 0
  · intro h i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact h

private theorem allTrip (P : Fin (0 + 1) → Prop) :
    (∀ i, P i) ↔ P 0 :=
  allOne P

private theorem allTwo (P : Fin (1 + 1) → Prop) :
    (∀ i, P i) ↔ P ⟨0, by decide⟩ ∧ P ⟨1, by decide⟩ := by
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · intro h i
    refine Fin.cases ?_ ?_ i
    · exact h.1
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact h.2

private theorem sumOne (f : Fin 1 → ℝ) :
    (∑ i, f i) = f 0 := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
    apply Finset.ext
    intro i
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _),
      fun _ => Finset.mem_univ _⟩
  rw [hu, Finset.sum_singleton]

private theorem admissible :
    (WholeReference.model cfg).accepts sampleInput := by
  constructor
  · intro g
    constructor
    · exact (zero_lt_one : (0 : ℝ) < 1)
    · change (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩
      decide
  · intro b
    exact ⟨(zero_lt_one : (0 : ℝ) < 1), le_rfl⟩

private theorem candidateFeasible :
    (submitted cfg).feasible sampleInput runPlan := by
  dsimp only [submitted, sampleInput, runPlan, cfg]
  simp only [allOne, allTrip, allTwo, sumOne]
  norm_num [abs_le, Fin.ext_iff]

-- The submitted big-M bound permits pickup at time one despite arrival at time zero.
private theorem referenceInfeasible :
    ¬ (WholeReference.model cfg).feasible sampleInput runPlan := by
  change ¬ WholeReference.feasible sampleInput runPlan
  intro h
  have hs := h.2.2.2.1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 2)
  have hf : firstStop sampleInput (0 : Fin 1) (0 : Fin 1) ≤
      (0 : Fin 2) := by
    simp [firstStop, sampleInput, cfg]
  have hp := (hs.2.2.2.2.2.2 hf (0 : Fin 1)).1 rfl
  norm_num [sampleInput, runPlan, cfg, Fin.ext_iff, abs_le] at hp

private theorem counterexample :
    ¬ PlanGraph.Equivalent (WholeReference.model cfg) (submitted cfg) := by
  refine PlanGraph.candOnly
    (a := WholeReference.model cfg) (b := submitted cfg)
    sampleInput runPlan admissible candidateFeasible ?_
  rintro ⟨y, hy, he, hv⟩
  change Plan cfg at y
  change y = runPlan at he
  subst y
  exact referenceInfeasible hy

end

end TransitWitness

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p)) := by
  intro h
  exact TransitWitness.counterexample (h TransitWitness.cfg)

#print axioms verified
