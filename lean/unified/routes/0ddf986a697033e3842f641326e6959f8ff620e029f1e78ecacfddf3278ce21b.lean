import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨Unit,1,1,0⟩
def d : Input p where
  horizon := 1
  poolOf := fun _ => 0
  classOf := fun _ => 0
  mu := fun _ => 1
  gamma := fun _ => 1
  penalty := fun _ => 0
  staffCost := fun _ => 1
  intensity := fun _ _ _ => 0
  clockA := fun _ _ _ => 1
  clockS := fun _ _ _ => 0
  clockH := fun _ _ _ => 0
  integral := fun _ _ => 0
  expect := fun f => f ()
  almostSure := fun e => e ()
  continuousOn := fun _ _ => True
  pathIntegrable := fun _ _ => True
  cadlag := fun _ _ => True
  finiteExpectation := fun _ => True
  poissonIndependent := fun _ _ _ _ => True
  queueOf := fun _ _ _ _ => 1
  historyMeasurable := fun _ _ _ _ _ _ => True
def x : Plan p := ⟨fun _ => 0,fun _ _ _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have err := (h.2.2.2.2.2.1 0)
    norm_num [d,p,x] at err
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
