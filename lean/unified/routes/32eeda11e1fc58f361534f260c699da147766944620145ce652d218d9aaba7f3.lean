import Proof
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace Boundary
-- This witness concerns only the unstructured public interface.
-- It does not refute the interpreted mathematical model in Proof.lean.
abbrev p : Parameter := ⟨Bool⟩
def pref : Nat → (Nat → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => pref n f + f n
def d : Input p where
  lead := 1
  holding := 1
  penalty := 1
  meanDemand := 0
  demand := fun _ _ => 0
  stock := fun _ w _ => if w then 1 else 0
  arrival := fun _ _ _ => 0
  conditional := fun _ _ _ _ => 0
  prefixSum := pref
  limsup := fun f => f 0
  almostSure := fun e => e false
  expect := fun f => f false
def x : Plan p := ⟨0⟩

theorem originalGraphsDiffer : ¬ (∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.refOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p,pref]
  · dsimp only [model,submitted]
    norm_num [d,p,x]
  · rintro ⟨y,h,e,v⟩
    change y = x at e
    subst y
    exact one_ne_zero (α:=ℝ) ((h.2.1 true).1)
end Boundary
end
#print axioms Boundary.originalGraphsDiffer
#check Boundary.originalGraphsDiffer
