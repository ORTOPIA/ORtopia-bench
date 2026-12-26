import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨1,Unit,Unit,ℝ⟩
def d : Input p where
  discount := 1
  holding := fun _ => 1
  matrix := fun _ _ => 1
  brownian := fun _ _ _ _ => 0
  almostSure := fun _ e => e ()
  adapted := fun _ _ => True
  cadlag := fun f => f 0 ≠ 0
  expect := fun _ f => f ()
  integral := fun f => f 0
def x : Plan p := ⟨(),fun _ _ _ => 1⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,Fin.forall_fin_one]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    exact ((h.2 0).1.2.2) rfl
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
