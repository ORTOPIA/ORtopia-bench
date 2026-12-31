import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace RailLoad
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false

-- Stops 0, 1, 2. A single package boards at 0, alights at 2.
-- The confirmed train only runs from 1 to 2. Include both alternative kinds.
abbrev size : Parameter := ⟨3,3,1,1⟩
def kind (k : Train size) : TrainKind :=
  if k.val = 0 then .confirmed else if k.val = 1 then .reservable else .cargo

def data : Input size :=
  { kind := kind
    route := fun k => if k.val = 0 then {1,2} else {0,1,2}
    first := fun k => if k.val = 0 then 1 else 0
    probability := fun _ => 1
    demand := fun _ _ => 1
    board := fun _ s => decide (s.val = 0)
    alight := fun _ s => decide (s.val = 2)
    transition := fun _ r s => if r.val + 1 = s.val then 1 else 0
    handling := fun _ _ => 1
    residual := fun _ _ => 1
    confirmedCap := 1
    compartmentCap := 1
    cargoCap := 1
    maxReserve := 1
    reserveCost := fun _ => 1
    cargoCost := fun _ => 1
    revenue := fun _ => 2
    delay := fun _ _ => 0
    rejection := fun _ => 1 }

def accepted : Plan size :=
  ⟨fun _ => 0,fun _ => false,fun _ => false,fun _ k _ => if k.val = 0 then 1 else 0,
    fun _ _ => 0,fun _ _ _ => 0⟩

theorem legalData : (model size).accepts data := by
  norm_num [model,legal,size,data,Train,Scenario,Stop,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]

theorem submittedPlan : (submitted size).feasible data accepted := by
  dsimp only [submitted,data,kind,accepted,size]
  norm_num [Train,Scenario,Order,Stop,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  constructor
  · decide
  · split <;> norm_num

-- Even the workload inequality over ALL global locations holds, including
-- the missing origin. The separation does not rely on any workload mask.
theorem handlingAll (k : Train size) (s : Stop size) :
    (∑ i, (bit (data.board i s) + bit (data.alight i s)) * accepted.assign 0 k i) ≤
      data.handling k s := by
  revert k s
  norm_num [data,accepted,bit,Train,Order,Stop,size,Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]

-- Forget the entire submitted onboard array and all other auxiliary fields.
-- No choice of onboard counts can rescue the same real allocation.
theorem impossible (x : Plan size) (h : feasible data x) :
    x.assign 0 0 0 ≠ 1 := by
  intro eq
  have first := h.2.2.2.2.2.1 0 0
  have step := h.2.2.2.2.2.2.1 0 0 2 (by simp [data]) (by decide)
  norm_num [data,size,bit,Order,Fin.sum_univ_succ,Fin.sum_univ_zero] at first
  norm_num [data,size,bit,Order,Fin.sum_univ_succ,Fin.sum_univ_zero,eq,first] at step
  have nn : (0 : ℝ) ≤ x.aboard 0 0 2 := Nat.cast_nonneg _
  linarith

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a := model size) (b := submitted size) data accepted legalData submittedPlan ?_ (h size)
  rintro ⟨y,hy,hp,_⟩
  change y = accepted at hp
  subst y
  exact impossible accepted hy rfl
end
end RailLoad
#print axioms RailLoad.legalData
#print axioms RailLoad.submittedPlan
#print axioms RailLoad.handlingAll
#print axioms RailLoad.impossible
#print axioms RailLoad.separation
