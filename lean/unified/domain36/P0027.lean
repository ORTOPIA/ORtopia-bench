
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- The right-hand side of (15) has to assign a single value at each node.
def definedBalance (d : GInput p) : Prop :=
  ∀ r, ∃ b : N p → ℤ, b (d.origin r) = 1 ∧ b (d.dest r) = -1

theorem defined_iff (d : GInput p) :
    definedBalance d ↔ ∀ r, d.origin r ≠ d.dest r := by
  constructor
  · intro h r e
    obtain ⟨b,ho,hd⟩ := h r
    rw [e,hd] at ho
    norm_num at ho
  · intro h r
    exact ⟨fun i => if i = d.origin r then 1 else -1,if_pos rfl,if_neg (h r).symm⟩

theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d) (b : definedBalance d) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v :=
  (R15.compared32 p).2 d ⟨h,(defined_iff d).mp b⟩
end Domain36
end
#print axioms Domain36.defined_iff
#print axioms Domain36.graph
