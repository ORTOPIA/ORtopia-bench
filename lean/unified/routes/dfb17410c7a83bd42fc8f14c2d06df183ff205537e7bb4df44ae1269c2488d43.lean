import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨2,Unit,ℝ⟩
def d : Input p where
  step := 1
  strike := 1
  spot := fun _ _ => 1
  variance := fun _ _ => 0
  shortRate := fun _ _ => 0
  measurable := fun _ f => ¬ f ()
  expectation := fun f => f ()
  observedFiltration := fun _ _ _ _ => True
  riskNeutralLaw := fun _ _ _ _ => True
def x : Plan p := ⟨fun _ _ => False⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    exact h.2.1 0 (fun _ => True) trivial
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
