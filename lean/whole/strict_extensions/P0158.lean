import Parameterized
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace Boundary
open WholeReference
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
def p : Parameter := ⟨0,fun _ => 1,1,1⟩
def d : Input p where
 shortStart := fun _ => 0
 shortEnd := fun _ => 1
 depot := fun _ _ => true
 run := fun _ _ => 0
 stop := fun _ _ => 0
 lowStart := fun _ _ => 1
 highStart := fun _ _ => 1
 minHeadway := 0
 maxHeadway := 1
 minTurn := 0
 maxTurn := 1
 fleet := 2
 capacity := 1
 probability := fun _ => 1
 beginPeriod := fun _ => 0
 endPeriod := fun _ => 1
 rate := fun _ _ _ _ _ => 0
 sensitivity := 0
 transferScale := 1
 highLoad := 1
 lowLoad := 0
 underuse := 1
 weight := fun _ => 1
 scale := fun _ => 1
def run : Decision p where
 start := fun _ _ => 1
 short := fun _ _ => false
 turn := fun _ _ _ _ => false
 board := fun _ _ _ _ _ _ => 0
 queue := fun _ _ _ _ _ _ => 0
 afterBoard := fun _ _ _ _ _ => 0
 physicalStart := fun _ _ => 0
 physicalEnd := fun _ _ => last p
 terminalQueue := fun _ _ _ _ _ => 0
def priorB (q : ℝ) (_ : Fin p.scenarios) (_ : Dir) (i j : Station p) (c : Class) :=
  if i = 0 ∧ j = 1 ∧ c = 0 then q else 0
theorem accepted (q : ℝ) : (model p).accepts d ∧ externalInputs p d 100 1 (priorB q) := by
  norm_num [model,d,p,externalInputs,Class,Station,Dir,Scenario]
  decide
theorem valid : (model p).feasible d run := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [rail,run,bit,trainsNeeded,d,p,Train,Dir,Fin.forall_fin_succ]
  · norm_num [endpoints,run]
  · norm_num [passengerFlow,run,continuing,transfers,prior,share,newDemand,beforeAlight,
      boarding,demandAt,d,p]
  · norm_num [terminalDemand,run,d,p]
theorem gap (q : ℝ) (hq : 0 < q) : ¬ samePairs p d 100 1 (priorB q) := by
  intro eq
  obtain ⟨x,h,_,_⟩ := ((eq (accepted q).1).2 run.toPlan _).mpr ⟨_,valid,rfl,rfl⟩
  have b := h.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0,by decide⟩ 0 ⟨0,by decide⟩ 0 1 0 (by decide)
  norm_num [priorB,p,d] at b
  linarith only [b,hq]
end
end Boundary
#print axioms Boundary.accepted
#print axioms Boundary.valid
#print axioms Boundary.gap

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2, externalInputs p d aux0 aux1 aux2 ∧ ¬ samePairs p d aux0 aux1 aux2 :=
  ⟨Boundary.p,Boundary.d,(Boundary.accepted 1).1,_,_,_,(Boundary.accepted 1).2,Boundary.gap 1 zero_lt_one⟩
#print axioms extensionWitness
