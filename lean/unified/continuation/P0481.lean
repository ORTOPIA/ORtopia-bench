import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

open WholeReference
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SourcePower

-- A single time and scenario, no trips, lines or aggregators. The reference
-- identifies the source coordinate with 2; the submission requires its square.
abbrev index : Parameter := ⟨0,0,1,1,0⟩
def input : Input index where
  frozen := ⟨fun _ => false, fun _ => false, fun _ _ => false⟩
  start := fun _ => 0
  finish := fun _ => 0
  duration := fun _ => 0
  deadhead := fun _ => 0
  outbound := fun _ => 0
  inbound := fun _ => 0
  serviceEnergy := fun _ => 0
  outEnergy := fun _ => 0
  inEnergy := fun _ => 0
  transferEnergy := fun _ _ => 0
  terminal := fun _ => 0
  depot := 0
  minute := fun _ => 0
  rating := fun _ => 1
  bigM := 1
  unitPrice := 1
  lowEnergy := 0
  highEnergy := 1
  period := 1
  basePower := 1
  lowV := 2
  highV := 2
  sourceV := 2
  penalty := 0
  market := fun _ _ => 0
  probability := fun _ => 1
  demandP := fun _ _ => 0
  demandQ := fun _ _ => 0
  compensation := fun _ _ => 0
  energyCap := fun _ => 0
  powerCap := fun _ => 0
  unmetPrice := fun _ => 0
  pvCap := fun _ _ _ => 0
  resistance := fun _ => 0
  reactance := fun _ => 0
  registered := fun _ _ => false
  shared := false
  window := .tail
  voltage := .hard

def plan : Plan index where
  charge := fun _ _ => 0
  offer := fun _ _ _ => 0
  response := fun _ _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩
  solar := fun _ _ _ => 0
  capacitor := fun _ _ => 0
  voltage := fun _ _ _ => 2
  active := fun _ _ _ => 0
  reactive := fun _ _ _ => 0
  current := fun _ _ _ => 0
def act : Decision index := ⟨plan, fun _ => 0, fun _ => 0⟩

theorem accepted : (model index).accepts input := by
  refine ⟨by decide,zero_lt_one,zero_lt_one,zero_lt_one,
    fun i => Fin.elim0 i,fun _ => ⟨le_rfl,zero_lt_one⟩,
    fun _ => zero_le_one,?_,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
  · norm_num [input,W,index]
  · intro s _
    simp [procurement,Trip,index]

theorem feasible : (model index).feasible input act := by
  refine ⟨⟨fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    ⟨?_,?_,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  · intro f
    cases f
  · intro b w t
    norm_num [within,input,act,plan]
  · intro w t
    simp [activeNet,reactiveNet,busLoad,input,act,plan,Trip,G,index]

theorem noLift : ¬ PlanGraph.Reachable (submitted index) input plan
    ((model index).value input act) := by
  rintro ⟨⟨a,rest⟩,ok,obs,_⟩
  change a = plan at obs
  subst a
  have bad := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0
  change (2 : ℝ) = 2 * 2 at bad
  norm_num at bad
end SourcePower

open SourcePower
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  exact noLift (((h index).2 input accepted plan _).mp ⟨act,feasible,rfl,rfl⟩)
#print axioms verified
end
