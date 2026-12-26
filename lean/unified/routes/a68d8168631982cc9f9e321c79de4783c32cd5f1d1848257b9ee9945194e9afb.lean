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
  arrivalRate := 1
  meanService := 1
  area := 1
  arrival := fun _ n => n
  duration := fun _ _ => 1
  jobX := fun _ _ => 0
  jobY := fun _ _ => 0
  inside := fun _ _ => True
  expect := fun f => f ()
  almostSure := fun e => e ()
  unitSpeedOrWaiting := fun _ _ => True
  boundedConvexArea := fun _ _ => True
  poissonArrivals := fun _ _ => True
  uniformIndependent := fun _ _ _ => True
  iidService := fun _ _ => True
  visibleReal := fun _ _ => True
  visibleEvent := fun _ _ => True
  limitMean := fun f => f 0
  converges := fun f => f 0 = 1
def x : Plan p := ⟨fun _ n => n, fun _ n => n, fun _ _ => 0, fun _ _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · dsimp only [model]
    norm_num [d,p,x,sq_nonneg]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    have err := h.2.2.2.2.1
    norm_num [d,x] at err
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
