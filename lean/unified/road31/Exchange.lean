import Rows
import Shape
import Timing
namespace Road31
noncomputable section
open WholeReference Road Finset Classical
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 3000000
attribute [local instance] Classical.propDecidable
variable {p : Parameter} {d : Input p}

theorem feasible (hd : (gold p).accepts d) (x : Plan p) :
    (submitted p).feasible d x ↔ packed x ∧ (gold p).feasible d x := by
  rw [reduced]
  constructor
  · rintro ⟨hp,hc,h⟩
    refine ⟨hp,?_,hc⟩
    intro k r e
    obtain ⟨hs,ho,hw⟩ := h k r e
    obtain ⟨a,b,t⟩ := (timeRows hd r hs.1).mpr hw
    exact (fromRoute hd (r:=r) (A:=assigned r) ⟨a,b,t,shapeBack r hs ho⟩).1
  · rintro ⟨hp,h⟩
    refine ⟨hp,h.2,?_⟩
    intro k r e
    obtain ⟨a,b⟩ := shapeForward hd r (h.1 k r e)
    obtain ⟨l,u,t,_⟩ := toRoute hd r (h.1 k r e)
    exact ⟨a,b,(timeRows hd r a.1).mp ⟨l,u,t⟩⟩

-- Observe the multiset of complete routes, with all stop and return times.
-- Only the numbering of identical vehicles is forgotten.
def routes (x : Plan p) (f : Route p → ℕ) := ∑ k, (x k).elim 0 f

theorem exchange : ∀ p : GParam, (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d →
      (∀ x, (WholeReference.model p).feasible d x →
        (submitted p).feasible d (reorder x) ∧
        routes ((submitted p).observe d (reorder x)) = routes ((WholeReference.model p).observe d x) ∧
        (submitted p).value d (reorder x) = (WholeReference.model p).value d x) ∧
      (∀ y, (submitted p).feasible d y →
        (WholeReference.model p).feasible d y ∧
        (WholeReference.model p).observe d y = (submitted p).observe d y ∧
        (WholeReference.model p).value d y = (submitted p).value d y) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd
  constructor
  · intro x hx
    refine ⟨(feasible hd _).mpr ⟨leftJustified x,Road31.restore x hx⟩,funext (total x),?_⟩
    exact (invoice d (reorder x)).trans ((total x (revenue d)).trans
      ((invoice d x).symm.trans (price d x)))
  · intro y hy
    exact ⟨((feasible hd _).mp hy).2,rfl,(price d y).symm⟩
end
end Road31
#print axioms Road31.exchange
