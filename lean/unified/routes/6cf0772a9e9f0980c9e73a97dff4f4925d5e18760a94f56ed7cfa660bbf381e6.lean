import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨Unit⟩
def d : Input p where
  lead := 1
  gamma := 1
  unitUp := 0
  unitDown := 0
  drift := 0
  variance := 0
  holding := fun s => |s|
  init := fun _ => 0
  brown := fun _ _ => 1
  cadlagNonnegativeTime := fun _ => True
  convex := fun _ => True
  piecewiseSmooth := fun _ => True
  boundedSlope := fun _ => True
  brownianLaw := fun _ _ _ => True
  measurableAt := fun _ _ => True
  halfLineIntegral := fun f => f 0
  stieltjes := fun _ _ => 0
  expectation := fun f => f ()
  finiteIncrementMean := fun _ _ _ => True
def x : Plan p := ⟨fun _ _ => 0,fun _ _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    dsimp only [model,submitted] at v
    norm_num [d,p,x] at v
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
