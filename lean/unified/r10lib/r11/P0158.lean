import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000
abbrev pair : GParam := ⟨0,fun _ => 1,1,1⟩
def data : GInput pair where
  shortStart := fun _ => 0
  shortEnd := fun _ => 1
  depot := fun _ _ => true
  run := fun _ _ => 1
  stop := fun _ _ => 0
  lowStart := fun _ _ => 1
  highStart := fun _ _ => 1
  minHeadway := 1
  maxHeadway := 2
  minTurn := 1
  maxTurn := 2
  fleet := 2
  capacity := 1
  probability := fun _ => 1
  beginPeriod := fun _ => 0
  endPeriod := fun _ => 1
  rate := fun _ _ s j _ => if s < j then 1 else 0
  sensitivity := 1
  transferScale := 1
  highLoad := 1/2
  lowLoad := 0
  underuse := 1
  weight := fun c => if c = 0 then 1 else 0
  scale := fun _ => 1
def witness : Decision pair where
  start := fun _ _ => 1
  short := fun _ _ => false
  turn := fun _ _ _ _ => false
  board := fun _ _ _ s j c => if s < j ∧ c = 0 then 1 else 0
  queue := fun _ _ _ s j c => if s < j ∧ c = 0 then 1 else 0
  afterBoard := fun _ _ _ s j => if s < j then 1 else 0
  physicalStart := fun _ _ => 0
  physicalEnd := fun _ _ => last pair
  terminalQueue := fun _ _ _ _ _ => 0
theorem f0 : (0:Fin 2) < 1 := by decide
theorem f1 : (2:Fin 3) ≠ 1 := by decide
theorem f2 : (2:Fin 3) ≠ 0 := by decide
theorem legal : (gold pair).accepts data := by
  norm_num [f0,f1,f2,-Finset.sum_boole,gold,model,data,pair,Fin.sum_univ_succ,Fin.forall_fin_succ,Station,Dir,Scenario]
  decide
theorem works : (gold pair).feasible data witness := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [f0,f1,f2,-Finset.sum_boole,rail,trainsNeeded,witness,bit,data,pair,Train,Dir,Fin.sum_univ_succ,Fin.forall_fin_succ]
  · simp [endpoints,witness]
  · intro w a k s
    have kz : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
    have ss : s = 0 ∨ s = 1 := by
      have hs : s.val < 2 := s.isLt
      exact (show s.val = 0 ∨ s.val = 1 by omega).imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases ss with rfl | rfl <;>
      norm_num [f0,f1,f2,-Finset.sum_boole,passengerFlow,newDemand,departure,prior,kz,transfers,beforeAlight,continuing,
       share,eligible,demandAt,boarding,data,witness,pair,Station,Class,Fin.sum_univ_succ,Fin.forall_fin_succ]
  · norm_num [f0,f1,f2,-Finset.sum_boole,terminalDemand,witness,data,departure,pair,Station,Train,Scenario,Class,Fin.sum_univ_succ,Fin.forall_fin_succ]
theorem cost : (gold pair).value data witness = 1 := by
  change ∑ w, data.probability w * score data witness w = (1 : ℝ)
  norm_num [f0,f1,f2,-Finset.sum_boole,score,witness,data,pair,last,Station,Scenario,Train,Dir,Fin.sum_univ_succ]
  split_ifs with ha hb <;> first | exact False.elim ((by decide : ¬ (0:Station pair) = Fin.last (pair.extraStations + 1)) ha) | norm_num <;> contradiction | norm_num <;> exfalso <;> omega
theorem rawFirst (x : (submitted pair).Raw data) (h : (submitted pair).feasible data x) (a : Dir) :
    x.2.2.2.1 0 a 0 0 = 0 := by
  have z := h.2.2.2.2.2.2.1 0 a 0 0
  simpa [Fin.sum_univ_succ] using z
theorem rawValue (x : (submitted pair).Raw data) (h : (submitted pair).feasible data x) :
    (submitted pair).value data x = 0 := by
  have hw := rawFirst x h
  unfold submitted
  dsimp only
  norm_num [f0,f1,f2,-Finset.sum_boole, data,pair,Fin.sum_univ_succ,hw]
theorem fullClaim : ¬ PlanGraph.Equivalent (gold pair) (submitted pair) := by
  apply PlanGraph.refOnly (a:=gold pair) (b:=submitted pair) data witness legal works
  rintro ⟨x,h,_,hv⟩
  have hv' := (rawValue x h).symm.trans (hv.trans cost)
  exact zero_ne_one hv'
end
#print axioms legal
#print axioms works
#print axioms cost
#print axioms rawFirst
#print axioms rawValue
#print axioms fullClaim

#check fullClaim


-- Require the full proposition on this run’s reference and submitted terms.
theorem R10CheckedClaim : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => fullClaim (h pair)
#print axioms R10CheckedClaim
