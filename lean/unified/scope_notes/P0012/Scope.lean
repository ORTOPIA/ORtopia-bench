import InputContract
import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators

set_option maxHeartbeats 3000000
def sourceInput (p : GParam) (d : GInput p) : Prop :=
  ((((↑((WholeReference.Parameter.slots p)) : (ℝ)) ≥ ((0) : (ℝ))) ∧ ((WholeReference.Input.normalEnd d) ≥ ((0) : (ℝ))) ∧ ((WholeReference.Input.normalEnd d) ≤ (↑((WholeReference.Parameter.slots p)) : (ℝ)))) ∧ (∀ v24 : (Fin (WholeReference.Parameter.patients p)), (∀ v28 : (Fin (2)), ((↑(((WholeReference.Input.duration d) v24 v28)) : (ℝ)) ≥ ((1) : (ℝ))))) ∧ (∀ v42 : (Fin (2)), (((∑ v47 : (WholeReference.R p v42), (if ((true) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ)))) + (∑ v61 : (Fin (1)), (if ((false) = (true)) then ((1) : (ℝ)) else ((0) : (ℝ))))) = (↑((if (v42 = ((0) : (Fin (2)))) then (WholeReference.Parameter.operatingRooms p) else (WholeReference.Parameter.recoveryRooms p))) : (ℝ)))) ∧ (∀ v87 : (Fin (2)), ((((WholeReference.Input.overtimeCost d) v87) ≥ ((0) : (ℝ))) ∧ (((WholeReference.Input.capacityCost d) v87) ≥ ((0) : (ℝ))))) ∧ (∃ v107 : (Nat), ((WholeReference.Input.normalEnd d) = (↑(v107) : (ℝ)))) ∧ (∃ v115 : (Fin (2)), (((WholeReference.Input.overtimeCost d) v115) > ((0) : (ℝ)))))
end

open WholeReference
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

-- One patient, one operating room, one distinct recovery room. K = T = 2.
-- The two off-stage auxiliary records carry one unit of paid overtime each.
def prm : Parameter := ⟨1,1,1,2⟩
def dat : Input prm := ⟨fun _ _ => 1, 2, fun _ => 1, fun _ => 1⟩
def pln : Plan prm where
  start := fun _ s _ t => decide (s.val = t.val)
  occupied := fun _ s _ t => decide (s.val = t.val)
  closed := fun _ _ _ => false
  stageLoad := fun s t => if s.val = t.val then 1 else 0
  complete := fun _ s => (s.val : ℝ) + 1
  roomEnd := fun _ _ => 2
  overtime := fun _ _ => 0
def paid : (submitted prm).Raw dat :=
  (pln, fun _ _ => (0, 1, fun _ => true))

theorem ok : (submitted prm).feasible dat paid := by
  unfold paid pln dat submitted prm
  dsimp
  simp only [R,rooms,I,T,S, Fin.sum_univ_two, Fin.forall_fin_two, Fin.forall_fin_one]
  norm_num [Fin.sum_univ_two, Fin.forall_fin_two, Fin.forall_fin_one]
  repeat' first | apply And.intro | (refine ⟨0,?_⟩; norm_num; done) | (refine ⟨1,?_⟩; norm_num; done) | (refine ⟨2,?_⟩; norm_num; done)

-- Full evaluation of the frozen 21 original AST rows on the finite witness.
-- Expander and input tables are recorded in check_original.py and original_witness.json.
theorem raw_data_horizon : (((2:ℤ) ≥ (0:ℤ)) ∧ ((2:ℤ) ≥ (0:ℤ)) ∧ ((2:ℤ) ≤ (2:ℤ))) := by decide
theorem raw_positive_service : ((((1:ℤ) ≥ (1:ℤ)) ∧ ((1:ℤ) ≥ (1:ℤ)))) := by decide
theorem raw_fixed_room_ranges : ((((if True then (1:ℤ) else (0:ℤ)) + (if False then (1:ℤ) else (0:ℤ))) = (1:ℤ)) ∧ (((if False then (1:ℤ) else (0:ℤ)) + (if True then (1:ℤ) else (0:ℤ))) = (1:ℤ))) := by decide
theorem raw_nonnegative_fees : ((((1:ℤ) ≥ (0:ℤ)) ∧ ((1:ℤ) ≥ (0:ℤ))) ∧ (((1:ℤ) ≥ (0:ℤ)) ∧ ((1:ℤ) ≥ (0:ℤ)))) := by decide
theorem raw_one_start : ((((((1:ℤ) + (0:ℤ) + (0:ℤ)) + ((0:ℤ) + (0:ℤ) + (0:ℤ))) = (1:ℤ)) ∧ ((((0:ℤ) + (0:ℤ) + (0:ℤ)) + ((0:ℤ) + (1:ℤ) + (0:ℤ))) = (1:ℤ)))) := by decide
theorem raw_no_late_start : (((((((0:ℤ) > ((2:ℤ) - (1:ℤ))) → ((1:ℤ) = (0:ℤ))) ∧ (((1:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((2:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ)))) ∧ ((((0:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((1:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((2:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))))) ∧ (((((0:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((1:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((2:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ)))) ∧ ((((0:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))) ∧ (((1:ℤ) > ((2:ℤ) - (1:ℤ))) → ((1:ℤ) = (0:ℤ))) ∧ (((2:ℤ) > ((2:ℤ) - (1:ℤ))) → ((0:ℤ) = (0:ℤ))))))) := by decide
theorem raw_start_in_fixed_room : ((((¬ True) → ((((1:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ))))) ∧ ((¬ False) → ((((0:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ)))))) ∧ (((¬ False) → ((((0:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ))))) ∧ ((¬ True) → ((((0:ℤ) = (0:ℤ)) ∧ ((1:ℤ) = (0:ℤ)) ∧ ((0:ℤ) = (0:ℤ))))))) := by decide
theorem raw_room_nonoverlap : ((((((0:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((1:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((2:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ)))) ∧ ((((0:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((1:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((2:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))))) ∧ (((((0:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((1:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((2:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ)))) ∧ ((((0:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((0:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((0:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((1:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((1:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((1:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ))) ∧ (((2:ℤ) ≥ (1:ℤ)) → ((((if (((0:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((0:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((1:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≥ ((2:ℤ) - (1:ℤ))) ∧ ((2:ℤ) ≤ ((2:ℤ) - (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ≤ (1:ℤ)))))) := by decide
theorem raw_service_coverage : ((((((1:ℤ) = ((if (((0:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((0:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((0:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((0:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ))))) ∧ (((0:ℤ) = ((if (((0:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))))) ∧ ((((0:ℤ) = ((if (((0:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((1:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ))))) ∧ (((0:ℤ) = ((if (((0:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((1:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (0:ℤ)) ∧ ((0:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((1:ℤ) = ((if (((0:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((1:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))) ∧ ((0:ℤ) = ((if (((0:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((0:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)) + (if (((1:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((1:ℤ) + (1:ℤ)))) then (1:ℤ) else (0:ℤ)) + (if (((2:ℤ) ≤ (2:ℤ)) ∧ ((2:ℤ) < ((2:ℤ) + (1:ℤ)))) then (0:ℤ) else (0:ℤ)))))))) := by decide
theorem raw_stage_census : ((((1:ℤ) = (((1:ℤ) + (0:ℤ)))) ∧ ((0:ℤ) = (((0:ℤ) + (0:ℤ)))) ∧ ((0:ℤ) = (((0:ℤ) + (0:ℤ))))) ∧ (((0:ℤ) = (((0:ℤ) + (0:ℤ)))) ∧ ((1:ℤ) = (((0:ℤ) + (1:ℤ)))) ∧ ((0:ℤ) = (((0:ℤ) + (0:ℤ)))))) := by decide
theorem raw_stage_capacity : ((((1:ℤ) ≤ (1:ℤ)) ∧ ((0:ℤ) ≤ (1:ℤ)) ∧ ((0:ℤ) ≤ (1:ℤ))) ∧ (((0:ℤ) ≤ (1:ℤ)) ∧ ((1:ℤ) ≤ (1:ℤ)) ∧ ((0:ℤ) ≤ (1:ℤ)))) := by decide
theorem raw_exact_total_service : ((((1:ℤ) + (0:ℤ) + (0:ℤ)) = ((1:ℤ))) ∧ (((0:ℤ) + (1:ℤ) + (0:ℤ)) = ((1:ℤ)))) := by decide
theorem raw_completion_time : ((((1:ℤ) = (((((0:ℤ) + (1:ℤ)) * (1:ℤ)) + (((1:ℤ) + (1:ℤ)) * (0:ℤ)) + (((2:ℤ) + (1:ℤ)) * (0:ℤ))) + ((((0:ℤ) + (1:ℤ)) * (0:ℤ)) + (((1:ℤ) + (1:ℤ)) * (0:ℤ)) + (((2:ℤ) + (1:ℤ)) * (0:ℤ))))) ∧ ((2:ℤ) = (((((0:ℤ) + (1:ℤ)) * (0:ℤ)) + (((1:ℤ) + (1:ℤ)) * (0:ℤ)) + (((2:ℤ) + (1:ℤ)) * (0:ℤ))) + ((((0:ℤ) + (1:ℤ)) * (0:ℤ)) + (((1:ℤ) + (1:ℤ)) * (1:ℤ)) + (((2:ℤ) + (1:ℤ)) * (0:ℤ))))))) := by decide
theorem raw_recovery_not_early : ((((2:ℤ) - (1:ℤ)) ≥ (1:ℤ))) := by decide
theorem raw_recovery_deadline : (((2:ℤ) ≤ ((1:ℤ) + (1:ℤ)))) := by decide
theorem raw_room_end_nonnegative : ((((2:ℤ) ≥ (0:ℤ)) ∧ ((0:ℤ) ≥ (0:ℤ))) ∧ (((0:ℤ) ≥ (0:ℤ)) ∧ ((2:ℤ) ≥ (0:ℤ)))) := by decide
theorem raw_overtime_nonnegative : ((((0:ℤ) ≥ (0:ℤ)) ∧ ((1:ℤ) ≥ (0:ℤ))) ∧ (((1:ℤ) ≥ (0:ℤ)) ∧ ((0:ℤ) ≥ (0:ℤ)))) := by decide
theorem raw_overtime_lower_bound : ((((0:ℤ) ≥ ((2:ℤ) - (2:ℤ))) ∧ ((1:ℤ) ≥ ((0:ℤ) - (2:ℤ)))) ∧ (((1:ℤ) ≥ ((0:ℤ) - (2:ℤ))) ∧ ((0:ℤ) ≥ ((2:ℤ) - (2:ℤ))))) := by decide
theorem raw_closing_time_link : ((((((0:ℤ) < (2:ℤ)) → ((((0:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ)))) ∧ (((1:ℤ) < (2:ℤ)) → ((((1:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ)))) ∧ (((2:ℤ) < (2:ℤ)) → ((((2:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ))))) ∧ ((((0:ℤ) < (2:ℤ)) → ((((0:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ)))) ∧ (((1:ℤ) < (2:ℤ)) → ((((1:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ)))) ∧ (((2:ℤ) < (2:ℤ)) → ((((2:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ)))))) ∧ (((((0:ℤ) < (2:ℤ)) → ((((0:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ)))) ∧ (((1:ℤ) < (2:ℤ)) → ((((1:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ)))) ∧ (((2:ℤ) < (2:ℤ)) → ((((2:ℤ) + (1:ℤ)) - (0:ℤ)) ≤ ((2:ℤ) * (1:ℤ))))) ∧ ((((0:ℤ) < (2:ℤ)) → ((((0:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ)))) ∧ (((1:ℤ) < (2:ℤ)) → ((((1:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ)))) ∧ (((2:ℤ) < (2:ℤ)) → ((((2:ℤ) + (1:ℤ)) - (2:ℤ)) ≤ ((2:ℤ) * (0:ℤ))))))) := by decide
theorem raw_closing_service_link : ((((((0:ℤ) < (2:ℤ)) → (((1:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ))))) ∧ (((1:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ))))) ∧ (((2:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ)))))) ∧ ((((0:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ))))) ∧ (((1:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ))))) ∧ (((2:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ))))))) ∧ (((((0:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ))))) ∧ (((1:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ))))) ∧ (((2:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (1:ℤ)))))) ∧ ((((0:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ))))) ∧ (((1:ℤ) < (2:ℤ)) → (((1:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ))))) ∧ (((2:ℤ) < (2:ℤ)) → (((0:ℤ)) ≤ ((2:ℤ) * ((1:ℤ) - (0:ℤ)))))))) := by decide
theorem raw_total_cost : ((((1:ℤ) * ((0:ℤ) + (1:ℤ))) + ((1:ℤ) * ((1:ℤ) + (0:ℤ)))) + (((1:ℤ) * (1:ℤ)) + ((1:ℤ) * (1:ℤ)))) = (4:ℤ) := by decide

-- q is fixed by the input. Both room classes have size one and are disjoint.
def inRange (s r : Fin 2) : Bool := decide (s = r)
def posFee : Prop := ∃ s r : Fin 2, inRange s r = false ∧ dat.overtimeCost s > 0
theorem selected : posFee := by
  exact ⟨0,1,by decide,show (1:ℝ) > 0 from zero_lt_one⟩

open Classical in
def merged (zero : ModelJudge.Model (Input prm) (Plan prm) (Value prm)) :=
  if posFee then submitted prm else zero

theorem difference :
    PlanGraph.Reachable (submitted prm) dat pln (4:ℝ) ∧
    ¬ PlanGraph.Reachable (model prm) dat pln (4:ℝ) := by
  have ho : (submitted prm).value dat paid = (4:ℝ) := by
    unfold paid pln dat submitted prm
    norm_num [R, rooms, I, T, S, Fin.sum_univ_two]
  have hr : (model prm).value dat pln = (2:ℝ) := by
    unfold pln dat model prm
    norm_num [R, rooms, I, T, S, Fin.sum_univ_two]
  refine ⟨⟨paid,ok,rfl,ho⟩,?_⟩
  rintro ⟨z,_,hz,hv⟩
  change z = pln at hz
  rw [hz,hr] at hv
  norm_num at hv

theorem anyZero (zero : ModelJudge.Model (Input prm) (Plan prm) (Value prm)) :
    ¬ (PlanGraph.Reachable (model prm) dat pln (4:ℝ) ↔
       PlanGraph.Reachable (merged zero) dat pln (4:ℝ)) := by
  unfold merged
  rw [if_pos selected]
  exact fun e => difference.2 (e.mpr difference.1)

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro H
  have hd : (model prm).accepts dat := fun _ _ => Nat.zero_lt_succ 0
  apply anyZero (model prm)
  unfold merged
  rw [if_pos selected]
  exact (H prm).2 dat hd pln 4
end
open WholeReference
theorem witnessInSource : sourceInput prm dat := by
  unfold sourceInput prm dat
  dsimp
  norm_num [R, rooms, S, Fin.sum_univ_two, Fin.forall_fin_two, Fin.exists_fin_two]
  exact ⟨2, by norm_num⟩

theorem combinedWitness :
    (model prm).accepts dat ∧ sourceInput prm dat ∧ posFee ∧
    ∀ zero : ModelJudge.Model (Input prm) (Plan prm) (Value prm),
       ¬ (PlanGraph.Reachable (model prm) dat pln (4:ℝ) ↔
          PlanGraph.Reachable (merged zero) dat pln (4:ℝ)) :=
  ⟨fun _ _ => Nat.zero_lt_succ 0,witnessInSource,selected,anyZero⟩
#print axioms witnessInSource
#print axioms combinedWitness

#print axioms verified
