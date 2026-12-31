import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private nonnegative segmentSum endSum prefixNet terminalNet from WholeReference
open scoped BigOperators
namespace BatteryDomain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- Four hourly periods, positive heterogeneous drive, efficiencies .85,
-- and max{0, .6(y-70), .6(70-y)} for a 100-unit battery.
abbrev exampleP : Parameter := ⟨4,3⟩
def exampleD : Input exampleP where
  allowed := fun b r => ∀ i, -20 ≤ b i ∧ b i ≤ 20 ∧ -20 ≤ r i ∧ r i ≤ 20
  bill := fun b r => ∑ i, ((1 + (i.val : ℝ)) * b i - r i)
  chargeCap := fun _ => 20
  dischargeCap := fun _ => 20
  high := 100
  low := 0
  initialHigh := 70
  initialLow := 70
  terminalInitialHigh := 70
  terminalInitialLow := 70
  chargeEfficiency := 17/20
  dischargeEfficiency := 17/20
  delta := 1
  runningBudget := 1
  terminalBudget := 1
  runningWindow := 2
  terminalWindow := 2
  drive := fun i => (i.val : ℝ) + 1
  slope := fun n => if n.val = 0 then 0 else if n.val = 1 then 3/5 else -3/5
  intercept := fun n => if n.val = 0 then 0 else if n.val = 1 then -42 else 42

def plan (z : ℝ) : Plan exampleP :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 0,6,
    ⟨fun _ => 0,fun _ => 0,fun k i => if k.val = 0 ∧ i.val = 1 then z else 0,fun _ _ => 0⟩,
    ⟨fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩⟩

theorem legalData : (model exampleP).accepts exampleD := by
  refine ⟨?_,?_,?_,?_,⟨2,by decide,?_⟩,⟨2,by decide,?_⟩⟩ <;> norm_num [exampleD]

theorem submittedPlan (z : ℝ) : (submitted exampleP).feasible exampleD (plan z) := by
  dsimp only [submitted,exampleD,plan,exampleP]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_succ,Fin.val_zero]
  norm_num [show (2:Fin 4) ≠ 0 by decide,show (2:Fin 3).succ ≠ 0 by decide,
    show ¬ (2:Fin 4) ≤ 1 by decide,show (1:Fin 4) ≤ 2 by decide,
    show (1:Fin 4) ≤ (2:Fin 3).succ by decide,show (2:Fin 4) ≤ (2:Fin 3).succ by decide,
    show (2:Fin 3) ≠ 0 by decide,show ¬ (2:Fin 3) ≤ 1 by decide]

theorem unchanged (z : ℝ) : (submitted exampleP).value exampleD (plan z) = 6 := by
  dsimp only [submitted,exampleD,plan,exampleP]
  norm_num

-- LP-b explicitly requires an entire nonnegative K × K matrix, including
-- the coordinate (1,2), despite the sums in (34) using only l ≤ k.
theorem fullDomain (y : Plan exampleP) (hy : (model exampleP).feasible exampleD y) :
    0 ≤ y.upper.prefixLevel 0 1 := (hy.2.1.2 0 1).1

theorem impossible (z : ℝ) (hz : z < 0) (y : Plan exampleP)
    (hy : (model exampleP).feasible exampleD y)
    (same : y.upper.prefixLevel 0 1 = (plan z).upper.prefixLevel 0 1) : False := by
  have h := fullDomain y hy
  rw [same] at h
  exact (not_le.mpr hz) (by simpa [plan] using h)

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model exampleP) (b := submitted exampleP) exampleD (plan (-1))
    legalData (submittedPlan (-1)) ?_ (h exampleP)
  rintro ⟨y,hy,hp,_⟩
  change y = plan (-1) at hp
  exact impossible (-1) (by norm_num) y hy (by rw [hp])
end
end BatteryDomain
#print axioms BatteryDomain.legalData
#print axioms BatteryDomain.submittedPlan
#print axioms BatteryDomain.unchanged
#print axioms BatteryDomain.fullDomain
#print axioms BatteryDomain.impossible
#print axioms BatteryDomain.separation
