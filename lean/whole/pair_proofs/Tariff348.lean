import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/- This module must be elaborated against the live, compiled conditional
   submission. Public plan and true cost do not depend on an auxiliary
   overlap convention. The separating fact concerns the arc decision alone.
   One revenue trip starts at 1, ends at 2, and the price changes at 1.
   The uniform-fee specialization gives H = 1 + |1| + |2| + |1| = 5. -/
namespace Tariff348
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

private abbrev size : Parameter := ⟨1,1,1⟩

private def allowed : Arc size → Bool
  | .follow _ _ => false
  | _ => true

private def run : Arc size → Bool
  | .start _ => true
  | .finish _ => true
  | _ => false

private def data : Input size where
  allowed := allowed
  travelTime := fun _ => 0
  travelEnergy := fun _ => 0
  beginTrip := fun _ => 1
  endTrip := fun _ => 2
  consumption := fun _ => 1
  reserve := fun _ => 1
  battery := 10
  chargeRate := 1
  fixed := 1
  maxVehicles := 1
  basePrice := 1
  changeAt := fun _ => 1
  changeBy := fun _ => 1

private def plan : Plan size where
  arc := run
  state := fun _ => 10
  chargeStart := fun _ _ => 0
  chargeEnd := fun _ _ => 0

theorem allowedInput : (WholeReference.model size).accepts data := by
  change legal data
  norm_num [legal, data, allowed, size]

theorem route : (WholeReference.model size).feasible data plan := by
  change WholeReference.feasible data plan
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    cases a <;> simp [plan, run, data, allowed] at *
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · simp [depart, plan, run, bit, Trip, Copy, size, Fin.sum_univ_one]
    · simp [arrive, depart, plan, run, bit, Trip, Copy, size, Fin.sum_univ_one]
    · intro S src _ _ _
      exact src i rfl
  all_goals norm_num [plan, run, data, bit, Trip, Copy, size, Fin.sum_univ_one]

theorem cost : (WholeReference.model size).value data plan = 1 := by
  dsimp only [WholeReference.model]
  norm_num [plan, run, data, bit, Trip, Copy, size, Fin.sum_univ_one]

-- Read three conjunction projections in the *current* Submission.
-- All other constraints and even the objective can be left arbitrary.
theorem missingIdleArc :
    data.allowed (.charge 0 0) = true ∧ plan.arc (.charge 0 0) = false ∧
    ¬ ∃ y, (submitted size).feasible data y ∧
        ((submitted size).observe data y).arc (.charge 0 0) = false := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨y, hy, ha⟩
  dsimp only [submitted] at ha hy
  have lower := (hy.2.2.1 0 0 rfl).2.2 (1 : Fin 2)
  have upper := (hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 rfl).2.2
  have overlap := (hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 rfl (1 : Fin 2)).2.1
  change y.1.arc (.charge 0 0) = false at ha
  simp only [ha, Bool.false_eq_true, if_false, mul_zero] at upper
  norm_num [data, size, Fin.sum_univ_one] at overlap
  linarith only [lower, upper, overlap]

theorem separation : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  obtain ⟨y, hy, he, _⟩ := ((h size).2 data allowedInput plan 1).mp ⟨plan, route, rfl, cost⟩
  apply missingIdleArc.2.2
  exact ⟨y, hy, by rw [he]; rfl⟩

end
end Tariff348
#print axioms Tariff348.allowedInput
#print axioms Tariff348.route
#print axioms Tariff348.cost
#print axioms Tariff348.missingIdleArc
#print axioms Tariff348.separation
