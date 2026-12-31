import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Radius
open WholeReference
abbrev P : Parameter := ⟨1,1⟩
def D : Input P where
 home := fun _ => (0,0)
 radius := fun _ => 0
 siteRadius := fun _ => 1
 window := fun _ => (0,6)
 park := fun _ => (1,2)
 service := fun _ => 1
 quantity := fun _ => 1
 fleet := 1
 capacity := 2
 speed := 1
 fixedCost := fun _ => 1
 distance := fun _ _ => 1
 rate := fun _ _ => 1
 weights := fun _ => 1
def a : Allocation P := fun _ => (0,0)
def path : Route := ⟨[(some (0,0),1)],3⟩
def x : Plan P := ⟨a,fun _ => some path⟩
theorem lawful : (model P).accepts D := by norm_num [model,D,oneTask]
theorem exact : selected D a := by
  constructor
  · norm_num [assignment,D,a,sites,squared,Customer,P,Finset.univ_unique]
  · intro b _ 
    norm_num [sites,Customer,P,scatter,D,a,squared,Finset.univ_unique]
    positivity
theorem valid : (model P).feasible D x := by
  refine ⟨exact,?_,?_,?_⟩
  · norm_num [x,D,P,Locker]
  · intro k r hr
    change some path = some r at hr
    cases Option.some.inj hr
    norm_num [walk,path,D,x,a,sites,P,Customer,Finset.univ_unique]
  · norm_num [x,a,path,sites,P,Customer,Locker,Finset.univ_unique,visitCount]
theorem pairCounterexample :
 (model P).accepts D ∧ (∃ v, PlanGraph.Reachable (model P) D x v) ∧
 ¬ ∃ (freeArg0 : (Nat)) (freeArg1 : ((Fin freeArg0) → (Fin (WholeReference.Parameter.customers P)))) (freeArg2 : ((Fin freeArg0) → (ℝ))) (freeArg3 : ((Fin freeArg0) → (ℝ))) (freeArg4 : (ℝ)) (freeArg5 : (ℝ)) (freeArg6 : (ℝ)) (freeArg7 : ((Fin freeArg0) → (ℝ))) (freeArg8 : (((Nat) × (Nat)) → (ℝ))) (freeArg9 : (((Nat) × (Nat)) → (ℝ))) (freeArg10 : (((Nat) × (Nat)) → (ℝ))) (freeArg11 : ((Nat) → ((Nat) → (ℝ)))) (freeArg12 : ((Fin (WholeReference.Input.fleet D)) → (ℝ))),
 externalInputs P D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 freeArg10 freeArg11 freeArg12 := by
  refine ⟨lawful,⟨_,_,valid,rfl,rfl⟩,?_⟩
  rintro ⟨freeArg0,freeArg1,freeArg2,freeArg3,freeArg4,freeArg5,freeArg6,freeArg7,freeArg8,freeArg9,freeArg10,freeArg11,freeArg12,h⟩
  exact lt_irrefl (0:ℝ) (h.1.2 0).2.2.1
end Radius
#print axioms Radius.lawful
#print axioms Radius.exact
#print axioms Radius.valid
#print axioms Radius.pairCounterexample

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ¬ (∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12) :=
  by
    obtain ⟨ok,⟨v,x,h,_,_⟩,gap⟩ := Radius.pairCounterexample
    exact ⟨Radius.P,Radius.D,ok,⟨x,h⟩,gap⟩
#print axioms extensionWitness
