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
namespace EveryStop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- One train, two distinct depots, two stops, one OD, one size, one
-- occupied resource, two segments of duration 2 and two periods of length 5/2.
abbrev sample : Parameter := ⟨1,fun _ => 1,fun _ => 2,2,2,1,2,1,1⟩

def sampleD : Input sample where
  size := fun _ => 1
  duration := fun _ _ _ => 2
  resource := fun _ _ => {0}
  startDepot := fun _ => 0
  endDepot := fun _ => 1
  inventory := fun _ => 1
  stockPerCar := 3
  horizon := 5
  bigM := 20
  headway := 1
  couple := 1
  decouple := 1
  turnaround := 1
  dwell := 1
  periodLength := 5/2
  station := fun _ i => i
  stationSegment := fun _ i => i
  serves := fun _ => 0
  boardAt := fun _ => 0
  leaveAt := fun _ => 1
  serviceOrder := fun _ => 0
  rate := fun _ _ _ => 1

def sampleX : Plan sample :=
  ⟨fun _ => 0,fun _ e => e.val*2+1,fun _ => 1⟩
def raw : (submitted sample).Raw sampleD :=
  (sampleX,fun _ _ => (false,false),fun _ => (2,2))

theorem legalData : (model sample).accepts sampleD := by
  refine ⟨by norm_num [sampleD],by norm_num [sampleD],fun _ => show 0 < (1:Nat) from by decide,
    fun _ => show (0:Fin 2) < 1 from by decide,fun _ _ _ _ => Subsingleton.elim _ _⟩
theorem coversHorizon :
    (sample.periods : ℝ) * sampleD.periodLength = sampleD.horizon := by norm_num [sample,sampleD]

theorem submittedPlan : (submitted sample).feasible sampleD raw := by
  dsimp only [submitted,sampleD,sampleX,raw,sample]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_8 =>
    intro h
    refine ⟨fun i => decide (i.val = 0), fun i => if i.val = 0 then 2 else 0,?_⟩
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals try simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  all_goals norm_num [Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem charge : (submitted sample).value sampleD raw = 1 := by
  dsimp only [submitted,raw,sampleX,sample]
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem impossible (y : Plan sample) (h : (model sample).feasible sampleD y)
    (same : y.start 0 1 = sampleX.start 0 1) : False := by
  obtain ⟨v,o,b,time⟩ := h.1.2.2.2 0 1
  change y.start 0 1 = 3 at same
  change ↑(y.start 0 1) + (1:ℝ) = ↑v.val * (5/2) + ↑o at time
  rw [same] at time
  have s : v.val = 0 ∨ v.val = 1 := by
    have hv : v.val < 2 := v.isLt
    omega
  rcases s with t|t
  · rw [t] at time
    change (o:ℝ) ≤ 5 / 2 at b
    norm_num at time
    linarith
  · rw [t] at time
    norm_num at time
    have a : (o:ℝ) < 2 := by linarith
    have b : (1:ℝ) < o := by linarith
    have c : o < 2 := by exact_mod_cast a
    have e : 1 < o := by exact_mod_cast b
    omega
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model sample) (b := submitted sample) sampleD raw legalData submittedPlan ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  exact impossible y hy (by rw [hp])
end
end EveryStop
#print axioms EveryStop.legalData
#print axioms EveryStop.coversHorizon
#print axioms EveryStop.submittedPlan
#print axioms EveryStop.charge
#print axioms EveryStop.impossible
#print axioms EveryStop.separation
