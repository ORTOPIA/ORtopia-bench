import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨1,Unit⟩
def d : Input p where
  weight := fun _ => 1
  mean := fun _ => 0
  covariance := fun _ _ => 1
  alpha := 1/2
  radius := 1
  groundNorm := fun t => |t 0|
  isNorm := fun _ => True
  nominal := fun _ => 0
  gaussian := fun _ _ _ => True
  borel := fun _ => True
  probability := fun _ => True
  finiteFirst := fun _ => True
  jointProbability := fun _ => True
  finiteJointFirst := fun _ => False
  jointMass := fun _ _ => 0
  jointIntegral := fun _ _ => 0
  infimum := fun _ => 0
def x : Plan p := ⟨fun _ => 0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,Fin.forall_fin_one,Fin.exists_fin_one]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    obtain ⟨π,_,g,_⟩ := h.2
    exact g
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
