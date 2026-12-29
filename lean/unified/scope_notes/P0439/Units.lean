import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import InputContract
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
  ((((WholeReference.Parameter.contingencies p) > ((0) : (Nat))) ∧ ((WholeReference.Input.base d) > ((0) : (ℝ)))) ∧ (∀ v15 : (Fin (WholeReference.Parameter.buses p)), (let v19 : ((ℝ) × (ℝ)) := (let v23 : ((Fin (8)) → (ℝ)) := (fun v28 : (Fin (8)) => (if ((((WholeReference.Input.switched d) v15) = (true)) ∧ (∀ v39 : (Fin (8)), (((Fin.val v39) ≤ (Fin.val v28)) → ((((WholeReference.Input.blockCount d) v15 v39) > ((0) : (Nat))) ∧ (((WholeReference.Input.blockSusceptance d) v15 v39) ≠ ((0) : (ℝ))))))) then ((↑(((WholeReference.Input.blockCount d) v15 v28)) : (ℝ)) * ((WholeReference.Input.blockSusceptance d) v15 v28)) else ((0) : (ℝ)))); (Prod.mk (∑ v84 : (Fin (8)), (min ((0) : (ℝ)) (v23 v84))) (∑ v94 : (Fin (8)), (max ((0) : (ℝ)) (v23 v94))))); ((∀ v105 : (Bool), (((WholeReference.Input.loV d) v105 v15) ≤ ((WholeReference.Input.hiV d) v105 v15))) ∧ ((Prod.fst v19) ≤ (Prod.snd v19))))) ∧ (∀ v123 : (Fin (WholeReference.Parameter.generators p)), (((WholeReference.Generator.loP ((WholeReference.Input.gen d) v123)) ≤ (WholeReference.Generator.hiP ((WholeReference.Input.gen d) v123))) ∧ ((WholeReference.Generator.loQ ((WholeReference.Input.gen d) v123)) ≤ (WholeReference.Generator.hiQ ((WholeReference.Input.gen d) v123))) ∧ ((WholeReference.Generator.alpha ((WholeReference.Input.gen d) v123)) ≥ ((0) : (ℝ))))) ∧ (∀ v159 : (Fin (WholeReference.Parameter.generators p)), (((WholeReference.Generator.online ((WholeReference.Input.gen d) v159)) = (true)) → (((WholeReference.Parameter.samples p) v159) > ((0) : (Nat))))) ∧ (∀ v179 : (Fin (WholeReference.Parameter.branches p)), (((WholeReference.Branch.online ((WholeReference.Input.branch d) v179)) = (true)) → (((((WholeReference.Branch.resistance ((WholeReference.Input.branch d) v179)) ^ ((2) : Nat)) + ((WholeReference.Branch.reactance ((WholeReference.Input.branch d) v179)) ^ ((2) : Nat))) > ((0) : (ℝ))) ∧ (∀ v211 : (Bool), (((WholeReference.Branch.rating ((WholeReference.Input.branch d) v179)) v211) ≥ ((0) : (ℝ)))) ∧ (((WholeReference.Branch.transformer ((WholeReference.Input.branch d) v179)) = (true)) → (((WholeReference.Branch.winding1 ((WholeReference.Input.branch d) v179)) ≠ ((0) : (ℝ))) ∧ ((WholeReference.Branch.winding2 ((WholeReference.Input.branch d) v179)) ≠ ((0) : (ℝ))) ∧ ((abs ((WholeReference.Branch.winding1 ((WholeReference.Input.branch d) v179)) / (WholeReference.Branch.winding2 ((WholeReference.Input.branch d) v179)))) > ((0) : (ℝ)))))))) ∧ (∀ v267 : (Fin (WholeReference.Parameter.contingencies p)), ((∃ v272 : (Fin (WholeReference.Parameter.branches p)), ((((WholeReference.Input.outage d) v267) = ((Sum.inl v272) : ((Fin (WholeReference.Parameter.branches p)) ⊕ (Fin (WholeReference.Parameter.generators p))))) ∧ ((WholeReference.Branch.online ((WholeReference.Input.branch d) v272)) = (true)))) ∨ (∃ v299 : (Fin (WholeReference.Parameter.generators p)), ((((WholeReference.Input.outage d) v267) = ((Sum.inr v299) : ((Fin (WholeReference.Parameter.branches p)) ⊕ (Fin (WholeReference.Parameter.generators p))))) ∧ ((WholeReference.Generator.online ((WholeReference.Input.gen d) v299)) = (true)))))))
end
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
open WholeReference
open scoped BigOperators
noncomputable section

-- Two buses, one line and one transformer. Only the transformer trips.
-- At base one all physical-to-per-unit conversions are identities here.
abbrev prm : Parameter := ⟨2,1,2,1,2,0,fun _ => 1⟩
def dat : Input prm where
  base := 1
  reference := 0
  busNumber := fun i => i.val + 1
  area := fun _ => 1
  voltageBase := fun _ => 1
  loV := fun _ _ => 1
  hiV := fun _ _ => 1
  branch := fun e => ⟨0,1,if e.val = 0 then "A" else "B",true,decide (e.val = 1),
    0,1,if e.val = 0 then 2 else 0,0,0,1,1,0,fun emergency => if emergency then 1/2 else 1⟩
  gen := fun _ => ⟨0,"G",true,0,1,0,1,1⟩
  outage := fun _ => Sum.inl 1
  load := fun i => ⟨i,true,0,1⟩
  fixedShunt := fun j => Fin.elim0 j
  switched := fun _ => false
  blockCount := fun _ _ => 0
  blockSusceptance := fun _ _ => 0
  sampleMW := fun _ _ => 0
  sampleCost := fun _ _ => 0

theorem witnessInput : sourceInput prm dat := by
  unfold sourceInput dat prm
  dsimp
  norm_num [Fin.forall_fin_two,Fin.forall_fin_one,Fin.exists_fin_one,
    Fintype.sum_bool,Bool.forall_bool,Option.forall]

theorem normalization (b a : ℝ) (hb : 0 < b) :
    a / b * b = a ∧ b * a / b = a ∧ (b = 1 → a / b = a) := by
  constructor
  · rw [mul_comm (a/b), ← mul_div_assoc, mul_comm b, mul_div_assoc, div_self (ne_of_gt hb), mul_one]
  · constructor
    · rw [mul_comm, mul_div_assoc, div_self (ne_of_gt hb), mul_one]
    · intro h; rw [h, div_one]
end
#print axioms witnessInput
#print axioms normalization
