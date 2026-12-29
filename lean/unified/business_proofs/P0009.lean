import Boundary
import Repair
set_option autoImplicit false
namespace Business0009
-- Nonnegative quoted fee data; no restriction on decisions or the tariff amount.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.corrected p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0009
#print axioms Business0009.allPairs
#print axioms Domain36.graph
#print axioms Domain36.feesSuffice

#print axioms Domain37.separation
#print axioms Domain37.firstMinimum
#print axioms Domain37.secondMinimum

-- BUSINESS EXTENSION
namespace Business0009
open WholeReference Rescue PlanGraph
variable {p : GParam}
set_option maxHeartbeats 2000000
set_option maxRecDepth 6400
theorem uniqueTotal (d : GInput p) (h : (model p).accepts d)
    (x : GPlan p) (q : N p → ℝ) (eq : ∀ i, q i = cost d x i + nextCost d q i)
    (k : ℕ) (i : N p) (depth : p.descendants < k + i.val) :
    total d x k i = q i := by
  induction k generalizing i with
  | zero => have := i.isLt; omega
  | succ k ih =>
    rw [total, eq i]
    apply congrArg (cost d x i + ·)
    apply Finset.sum_congr rfl
    intro j _
    split
    · next e =>
      have hlt := (descent d h _ _ e).1
      rw [ih j (by omega)]
    · rfl

theorem exactCriterion (d : GInput p) (h : (model p).accepts d) :
    (∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v) ↔
    ∀ x, (model p).feasible d x → ∀ i, 0 ≤ total d x (p.descendants+1) i := by
  refine ⟨?_, Domain36.graph p d h⟩
  intro allPairs x hx i
  obtain ⟨⟨y,q⟩,hy,e,_⟩ := (allPairs x _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at e
  subst y
  rw [uniqueTotal d h x q (Rescue.reverse d x q hy).2 _ i (by omega)]
  exact hy.1.2.2.2 i
end Business0009
#print axioms Business0009.exactCriterion
