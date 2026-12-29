import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace InventoryObservation
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

/- A centered first-period shock gives sales 1 or 3 and residual stocks
   9 or 7. Different second-period offers are history measurable. The
   submission evaluates its second-period price map at stock index 0. -/
abbrev p : Parameter := ⟨2,1,Bool,Bool⟩
def d : Input p where
  initial := fun _ => 10
  inMenu := fun z => ∀ i, z i = 1 ∨ z i = 2
  rate := fun _ _ => 2
  noise := fun w t _ _ => if t.val = 0 then (if w then 1 else -1) else 0
  observed := fun _ w t => if t.val = 0 then false else w
  stock := fun _ w n _ =>
    if n = 0 then 10 else if n = 1 then (if w then 7 else 9) else (if w then 5 else 7)
  almostSure := fun _ P => ∀ w, P w
  expect := fun _ f => (f false + f true)/2
def x : Plan p := ⟨fun h _ => if h then 2 else 1⟩
theorem legal : (model p).accepts d := by
  refine ⟨by decide,by decide,fun _ => by norm_num [d],?_⟩
  intro z h i
  rcases h i with he|he <;> norm_num [d,he]
theorem good : (model p).feasible d x := by
  refine ⟨?_,?_⟩
  · intro w i
    cases w <;> simp [x]
  · intro w
    refine ⟨fun _ => rfl,?_⟩
    intro t i
    have ht : t.val < 2 := t.isLt
    have : t.val = 0 ∨ t.val = 1 := by omega
    rcases this with ht|ht <;> cases w <;> norm_num [d,ht]
theorem bad (y : (submitted p).Raw d) (h : (submitted p).feasible d y)
    (he : (submitted p).observe d y = x) : False := by
  change y.1 = x at he
  have eq := congrFun ((h.2.1 false 1).trans (h.2.1 true 1).symm) 0
  rw [he] at eq
  norm_num [x,d,p] at eq
end
end InventoryObservation

open InventoryObservation
theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d legal x ((WholeReference.model p).value d x)).mp
    ⟨x,good,rfl,rfl⟩
  exact bad y hy he
#print axioms verified
