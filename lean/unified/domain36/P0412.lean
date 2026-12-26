
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- Events at equal times alight before boarding. A passenger boarded at
-- a visit can leave at the next one only after, not during, that boarding.
def afterBoarding (d : GInput p) : Prop :=
  ∀ l (i j : Visit l), i.val+1 = j.val → ∀ t : ℕ,
    t + d.offset l i + d.dwell l j < t + d.offset l j

theorem ordering (d : GInput p) : afterBoarding d ↔ R15.chronological d := by
  rw [R15.order_iff]
  constructor
  · intro h l i j a
    simpa using h l i j a 0
  · intro h l i j a t
    rw [Nat.add_assoc]
    exact Nat.add_lt_add_left (h l i j a) t

theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d)
    (served : Nonempty (Line p)) (order : afterBoarding d) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v :=
  (R15.compared32 p).2 d ⟨h,served,(ordering d).mp order⟩
end Domain36
end
#print axioms Domain36.ordering
#print axioms Domain36.graph
