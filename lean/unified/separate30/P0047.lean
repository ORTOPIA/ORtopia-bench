import GraphTransfer
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

-- UNFOLD_PRIVATE
namespace TrialP0047
/- R27: one passenger on the main route and two zero-population stops
   forming a disconnected 2-cycle, copied on both legs. Check every row
   of the registered model, not just a reduced network. -/
abbrev par : GParam := ⟨3,1⟩
abbrev p := par
abbrev node := N p
abbrev c (j : Fin 3) (b : Bool) : node := .inr (j,b)
def arc (a b : node) : Bool := decide (
  (a = .inl 0 ∧ b = c 0 false) ∨ (a = c 0 false ∧ b = .inl 1) ∨
  (a = .inl 2 ∧ b = c 0 true) ∨ (a = c 0 true ∧ b = .inl 3) ∨
  (a = c 1 false ∧ b = c 2 false) ∨ (a = c 2 false ∧ b = c 1 false) ∨
  (a = c 1 true ∧ b = c 2 true) ∨ (a = c 2 true ∧ b = c 1 true))
def d : GInput p := ⟨arc,fun _ _ => 0,fun _ _ _ => 1,fun i => if i.val=0 then 1 else 0,fun _ => 2,fun _ => 0,fun _ => 1,
  fun _ => 1,1,1,1,1/2,1,20⟩
def x : GPlan p := {
  takes := fun i j _ => arc i j
  unload := fun _ _ => false
  reload := fun _ _ => false
  anyUnload := fun _ => false
  anyReload := fun _ => false
  actual := fun _ _ => 0
  perceived := fun _ _ => 0
  load := fun i _ => if i = .inl 1 ∨ i = .inl 2 ∨ i = c 0 false then 1 else 0
  doneUnloading := fun _ => 0
  ready := fun _ => 0
  available := fun _ => 0
  ride := fun _ => 0
  unifiedActual := fun _ => 0
  unifiedPerceived := fun _ => 0
  loadSlack := fun _ _ _ => 0
  timeSlack := fun _ _ _ => 0
  actualLink := fun _ _ _ => 0
  perceivedLink := fun _ _ _ => 0
  excess := fun _ _ => 0
  side := fun _ _ => true
  factor := fun _ _ => 1 }
theorem admitted : (model p).accepts d := by
  refine ⟨by norm_num [d], fun _ => by dsimp [d]; split <;> norm_num, fun _ => by norm_num [d],?_,rfl,rfl⟩
  intro i j h
  change arc i j = true at h
  simp only [arc,decide_eq_true_eq] at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem deliveredPlan : (model p).feasible d x := by
  have outgoing : ∀ (a : I p) (t : Bool),
      (Finset.filter (fun j : node => arc (.inr (a,t)) j = true) Finset.univ).card = 1 := by decide
  have incoming : ∀ (a : I p) (t : Bool),
      (Finset.filter (fun j : node => arc j (.inr (a,t)) = true) Finset.univ).card = 1 := by decide
  have unit : (Finset.filter (fun i : I p => i.val=0) Finset.univ).card = 1 := by decide
  have h : True := trivial
  dsimp only [model]
  ortopia_open h [flows,exchange,loadAndTime,leftEnd,delivered,route,sends,receives,picked,pick,dropOff,bit,symmetricBound,demand]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [x,d,p,par,Fin.sum_univ_one,outgoing,incoming,unit]
    all_goals decide
  · simp [x,d,p,par,← ite_and,sub_eq_zero]
    intro r
    symm
    apply sub_eq_zero.mpr
    norm_cast
    revert r
    decide
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro i k
      simp [d,x]
      split <;> norm_num
    · intro k
      simp [d,x,p,par,outgoing,unit]
    · intro i j k a
      change arc i j = true at a
      simp only [arc,decide_eq_true_eq] at a
      rcases a with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
        norm_num [x,d,arc,c,Fin.ext_iff] <;> try decide
    · simp [d,x]
    · intro j
      refine ⟨le_rfl,le_rfl,?_⟩
      intro i k a
      change arc i (.inr j) = true at a
      norm_num [d,x,a]
  · simp [x,d]
  · simp [x,d]

theorem separate : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  apply PlanGraph.refOnly (a:=model p) (b:=submitted p) d x admitted deliveredPlan
  rintro ⟨y,hy,same,_⟩
  change y = x at same
  subst y
  have step : ∃ f : node → K p → ℝ, ∀ k i, (f i k ≥ 0 ∧ f i k ≤ (2*(p.requests:ℝ)+4)-1) ∧
      ∀ j, d.arc i j = true → f j k ≥ f i k + 1 -
      (2*(p.requests:ℝ)+4)*(1-(if d.arc i j = true ∧ x.takes i j k = true then 1 else 0)) := by
    first | exact hy.1 | ortopia_from hy
  obtain ⟨f,h⟩ := step
  have a := (h 0 (c 1 false)).2 (c 2 false) (by decide)
  have b := (h 0 (c 2 false)).2 (c 1 false) (by decide)
  rw [if_pos (by decide)] at a b
  linarith
end TrialP0047
end
