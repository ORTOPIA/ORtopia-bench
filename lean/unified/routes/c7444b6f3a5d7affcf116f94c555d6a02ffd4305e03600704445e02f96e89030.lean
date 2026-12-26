import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨1,1,Bool,Bool⟩
def d : Input p where
  warehouse := 0
  disposal := 0
  holding := fun _ => 1
  penalty := fun _ => 1
  shipping := fun _ => 0
  initial := false
  opening := fun _ _ => 0
  demand := fun _ _ _ => 0
  history := fun _ w _ => w
  advance := fun u _ _ => u
  almostSure := fun _ e => e false
  expect := fun _ f => f false
def x : Plan p := ⟨fun _ _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have err : true = false := h.1 true
    contradiction
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
