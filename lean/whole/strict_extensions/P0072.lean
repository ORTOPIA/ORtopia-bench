import Parameterized
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum
namespace Payload
open WholeReference
open scoped BigOperators
open private bit mountedCount from WholeReference
noncomputable section
set_option maxHeartbeats 2000000
def p : Parameter := ⟨0,1,1⟩
def d : Input p where
  arc := fun _ _ => false
  eligible := fun _ => false
  energyOK := fun _ _ => false
  truckTime := fun _ _ => 0
  flightTime := fun _ _ => 0
  truckService := fun _ => 0
  droneService := fun _ => 0
  prep := 0
  demand := fun _ => 0
  droneWeight := 2
  truckCap := 1
  mountCap := 1
  deadline := fun _ => 1
  mCount := 10
  mFanout := 10
  mLoad := fun _ => 10
  mDepart := fun _ => 10
  mDrive := fun _ _ => 10
  mFlight := fun _ _ => 10
  mSequence := fun _ _ _ => 10
  mReturn := fun _ _ => 10
def x : Plan p where
  drive := fun _ _ _ => false
  mounted := fun _ _ => true
  launch := fun _ _ => false
  delivery := fun _ _ => false
  sequence := fun _ _ => false
  allocated := fun _ _ => 0
  time := fun _ => 0
  dwell := fun _ => 0
theorem physical :
  d.droneWeight = (1:ℝ) + 1 ∧
  externalInputs p d (fun _ => 1) (fun _ => 1) 1 (fun _ => 1) 10 ∧
  (model p).accepts d := by
  norm_num [externalInputs, p, d, model]
theorem valid : feasibleRows p d (fun _ => 1) (fun _ => 1) 1 (fun _ => 1) 10 x := by
  norm_num [feasibleRows, p, x, d, Fintype.sum_unique]
theorem separated :
  ¬samePairs p d (fun _ => 1) (fun _ => 1) 1 (fun _ => 1) 10 := by
  intro eq
  obtain ⟨y,h,hy,_⟩ := ((eq physical.2.2).2 x _).mp
    ⟨x, valid, rfl, rfl⟩
  change y = x at hy
  subst y
  have load := h.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0,by decide⟩
  norm_num [d, p, x, mountedCount, bit, Fintype.sum_unique] at load
end
end Payload
#print axioms Payload.physical
#print axioms Payload.valid
#print axioms Payload.separated

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4, externalInputs p d aux0 aux1 aux2 aux3 aux4 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 :=
  ⟨Payload.p,Payload.d,Payload.physical.2.2,_,_,_,_,_,Payload.physical.2.1,Payload.separated⟩
#print axioms extensionWitness
