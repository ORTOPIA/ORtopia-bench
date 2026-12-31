import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/- The only rows needed for this proof are chargingHorizon, overlapDomain
   and overlapEndBound. Every changeAt k is the left boundary of the next
   tariff period. No specific horizon or objective expression is required. -/
namespace Manuscript
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable

abbrev Models := ∀ p : GParam, ModelJudge.Model (GInput p) (GPlan p) (GValue p)

/-- Only a necessary part of the manuscript. The horizon is fixed before
    the decision and overlap lengths may depend on the decision. The first
    period, whose left endpoint is zero, is not needed for this argument. -/
def Preserves (s : Models) : Prop :=
  ∀ (p : GParam) (d : GInput p), (WholeReference.model p).accepts d →
    ∃ H : ℝ, ∀ x : (s p).Raw d, (s p).feasible d x →
      ∃ overlap : Trip p → Copy p → Fin p.priceChanges → ℝ,
      ∀ i r, d.allowed (.charge i r) = true →
        let y := (s p).observe d x
        y.chargeEnd i r ≤ H * (if y.arc (.charge i r) then 1 else 0) ∧
        ∀ k, 0 ≤ overlap i r k ∧ overlap i r k ≤ y.chargeEnd i r - d.changeAt k

/-- Recover these rows directly from the compiled whole-model submission. -/
theorem current : Preserves submitted := by
  intro p d _
  refine ⟨(1 + ∑ i, (|d.beginTrip i| + |d.endTrip i|)) + (∑ j, |d.changeAt j|), ?_⟩
  intro y hy
  dsimp only [submitted] at hy
  refine ⟨fun i r k => y.2.1 i r k.succ, ?_⟩
  intro i r allowedArc
  refine ⟨(hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i r allowedArc).2.2, ?_⟩
  intro k
  have bound := (hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i r allowedArc k.succ).2.1
  have left : (∑ t : Fin p.priceChanges,
      if t.val.succ = k.succ.val then d.changeAt t else 0) = d.changeAt k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro t _ h
      exact if_neg (fun eq => h (Fin.ext (Nat.succ.inj eq)))
    · simp
  rw [left] at bound
  exact ⟨(hy.2.2.1 i r allowedArc).2.2 k.succ,bound⟩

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

/-- On the direct one-trip plan no billing choice can make a nonnegative
    overlap fit between the end of an unused arc and a positive tariff cut. -/
theorem rejected : ¬ ∃ s : Models,
    (∀ p, PlanGraph.Equivalent (WholeReference.model p) (s p)) ∧ Preserves s := by
  rintro ⟨s,eq,rows⟩
  obtain ⟨H,h⟩ := rows size data allowedInput
  obtain ⟨x,feasible,obs,_⟩ := ((eq size).2 data allowedInput plan 1).mp
    ⟨plan,route,rfl,cost⟩
  obtain ⟨overlap,conditions⟩ := h x feasible
  obtain ⟨finish,all⟩ := conditions 0 0 rfl
  obtain ⟨lo,hi⟩ := all 0
  rw [obs] at finish hi
  change plan.chargeEnd 0 0 ≤ H * (if false then 1 else 0) at finish
  change overlap 0 0 0 ≤ plan.chargeEnd 0 0 - 1 at hi
  simp only [Bool.false_eq_true, if_false, mul_zero] at finish
  linarith only [finish,lo,hi]

theorem direct : ¬ ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) :=
  fun eq => rejected ⟨submitted,eq,current⟩

end
end Manuscript
#print axioms Manuscript.current
#print axioms Manuscript.allowedInput
#print axioms Manuscript.route
#print axioms Manuscript.cost
#print axioms Manuscript.rejected
#print axioms Manuscript.direct
