
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- The prescribed scalar is a separate copy, absent from all typed-delay rows.
-- Keep its residual as well. In particular we never alter the indexed delay.
theorem scalar (d : GInput p) (x : GPlan p) :
    ((model p).feasible (encode d) x ↔ (model p).feasible d x) ∧
    (model p).value (encode d) x = (model p).value d x ∧
    ∀ i, ((encode d).prescribed i).map (restore d i) = d.prescribed i :=
  ⟨(unchanged d x).1,(unchanged d x).2.1,restored d⟩

theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔
      ∃ y : (_root_.submitted p).Raw (encode d),
        (_root_.submitted p).feasible (encode d) y ∧
        mask d ((_root_.submitted p).observe (encode d) y) = x ∧
        (_root_.submitted p).value (encode d) y = v := by
  exact (fullClaim p).1.2 d h
end Domain36
end
#print axioms Domain36.scalar
#print axioms Domain36.graph
