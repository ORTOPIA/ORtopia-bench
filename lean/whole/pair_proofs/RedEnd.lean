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
namespace RedEnd
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

abbrev p : Parameter := ⟨1,1,0⟩
def d : Input p := ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ _ => 1,
  fun i => if i.val < 4 then 0 else 4, fun _ => 0, fun _ => 1, 5, 30, fun _ => false,
  fun _ => false, fun _ => true, fun _ => {1}, fun _ => {1}, fun _ => 0, fun _ => 10,
  fun _ => 100, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
  10, 10, 2, 2, 5, 8, 7, 4, 2, 1, 2, 5, 1000,
  fun _ _ => ∅, fun _ _ => none, fun _ _ => none, fun _ => ∅, fun _ => ∅, fun _ => 0,
  fun _ => 1, fun _ _ => false, fun _ _ => false, fun _ _ => false⟩
def plan : Plan p := ⟨fun _ => 10,fun _ => 1,fun _ => 21⟩
def x : (submitted p).Raw d := ⟨plan,fun _ => 0,fun _ => 1,fun _ _ => 0⟩

theorem legalData : (model p).accepts d := by
  dsimp only [model, d, p]
  constructor
  · intro i
    constructor
    · split <;> omega
    · intro j h
      split <;> split <;> first | rfl | omega
  · norm_num [Fin.forall_fin_succ]

theorem submittedPlan : (submitted p).feasible d x := by
  dsimp only [submitted,x,plan,p,d]
  norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.ext_iff,Fin.val_succ, show (4:Phase).val = 4 from rfl]
  all_goals norm_num [show (4:Phase).val = 4 from rfl, Fin.val_succ, Fin.ext_iff, show (4:Fin 8).val = 4 from rfl]
  all_goals simp (config := {decide := true}) [Fin.ext_iff, show (4:Fin 8).val = 4 from rfl, show (2:Fin 3).val = 2 from rfl]
  all_goals norm_num

theorem impossible (y : Decision p) (h : y.toPlan = plan) (hy : (model p).feasible d y) : False := by
  have w := (hy.2.2 0).2
  have base := w.2.2.2.2.2.2.2.1
  have beta := w.2.2.2.2.2.2.2.2.2.1
  norm_num [h,plan,d,p,remainingRed,remainingGreen,green,bit,target,Fin.sum_univ_succ,
    Fin.ext_iff,Fin.val_succ, show (4:Phase).val = 4 from rfl, Fin.lt_def, Fin.le_def] at beta base
  split at beta <;> simp_all
  all_goals linarith

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d x legalData submittedPlan ?_ (h p)
  rintro ⟨y,hy,hp,_⟩
  exact impossible y hp hy
end
end RedEnd
#print axioms RedEnd.legalData
#print axioms RedEnd.submittedPlan
#print axioms RedEnd.impossible
#print axioms RedEnd.separation
