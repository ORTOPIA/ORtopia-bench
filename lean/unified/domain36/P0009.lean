
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
open Rescue
-- Permit signed price data when the induced continuation totals stay
-- nonnegative. All costs being nonnegative is only sufficient.
theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d)
    (totals : ∀ x, (model p).feasible d x → ∀ i, 0 ≤ total d x (p.descendants+1) i) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v := by
  intro y v
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    let q := total d x (p.descendants+1)
    have eq := fun i => recurs d h x (p.descendants+1) i (by omega)
    exact ⟨(x,q),forward d x q hx (totals x hx) eq,rfl,(costEq d h x q eq).symm⟩
  · rintro ⟨⟨x,q⟩,hy,rfl,rfl⟩
    obtain ⟨hx,eq⟩ := Rescue.reverse d x q hy
    exact ⟨x,hx,rfl,costEq d h x q eq⟩

theorem feesSuffice (p : GParam) (d : GInput p) (h : (model p).accepts d)
    (f : fees d) :
    ∀ x, (model p).feasible d x → ∀ i, 0 ≤ total d x (p.descendants+1) i :=
  fun x hx => total_pos d h x (nonneg d f x hx) (p.descendants+1)
end Domain36
end
#print axioms Domain36.graph
#print axioms Domain36.feesSuffice
