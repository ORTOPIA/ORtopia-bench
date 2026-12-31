import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace LaunchClocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

abbrev p0 : Parameter := ⟨1,0,1,0⟩
def d0 : Input p0 := ⟨fun _ => 2,0,1,fun _ => false,fun _ _ => 0,
  fun _ _ _ _ => 98,fun _ _ _ _ => 100,fun _ => 1,fun _ => 1,
  fun _ => 1,fun _ => 1,100⟩
def x0 : Plan p0 := ⟨fun s => if s.val = 0 then 0 else 1,
  fun _ _ s => decide (s.val = 0),fun _ _ _ => false,
  fun s => if s.val = 0 then 0 else 100,fun s => if s.val = 0 then 1 else 101,
  fun _ => 100,fun _ => 2,fun _ => 0,fun _ => 0,101⟩
def dep : Pos p0 → Customer p0 → ℝ := fun s _ => if s.val = 0 then 1 else 2
def arr : Interval p0 → Customer p0 → ℝ := fun _ _ => 100

theorem legalData : (model p0).accepts d0 := by
  exact ⟨by decide,fun _ _ _ => Subsingleton.elim _ _,fun i => by change ((2:Fin 3) ≠ 0 ∧ (2:Fin 3) ≠ 1); decide⟩

theorem submittedPlan : (submitted p0).feasible d0 (x0,dep,arr) := by
  dsimp only [submitted,d0,p0,x0,dep,arr]
  simp only [p0,Pos,Customer,Node,Interval,Drone,Nat.reduceAdd,Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.ext_iff]

-- Relabeling either reported drone clock cannot repair the violation.
-- Only the launch decision is fixed. Quantify over all other fields.
theorem impossible (y : Plan p0) (hy : (model p0).feasible d0 y)
    (fly : y.fly 0 0 0 = true) : False := by
  obtain ⟨depot,terminal,_,_,_,_,cover,_,intervals,_⟩ := hy
  have off := (cover 0).2.1 0
  have same := (intervals 0).2.2.2.1 0 0 0
  have flight := ((intervals 0).2.2.2.2 0 1 0).1
  change y.atNode 0 = 0 at depot
  change y.atNode 1 = 1 at terminal
  change y.fly 0 0 1 = false at off
  have a : (0:Interval p0).castSucc = 0 := by decide
  have b : (0:Interval p0).succ = 1 := by decide
  have expand (f : Drone p0 → ℝ) : (∑ u, f u) = f 0 := Fin.sum_univ_one f
  simp only [jobs,expand,a,b,fly,off] at same flight
  norm_num [atPlace,expand,a,b,fly,off,bit,depot,terminal,d0] at same flight
  linarith
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine PlanGraph.candOnly (a:=model p0) (b:=submitted p0) d0 (x0,dep,arr) legalData submittedPlan ?_ (h p0)
  rintro ⟨y,hy,hp,_⟩
  change y = x0 at hp
  exact impossible y hy (by rw [hp]; decide)
end
end LaunchClocks
#print axioms LaunchClocks.legalData
#print axioms LaunchClocks.submittedPlan
#print axioms LaunchClocks.impossible
#print axioms LaunchClocks.separation
