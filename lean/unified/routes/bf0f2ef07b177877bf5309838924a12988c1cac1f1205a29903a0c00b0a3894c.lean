import Upgrade

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
/-- Defined costs require a nonempty finite rank sum and positive conditioning radius. -/
theorem domain (p : GParam) (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔
      (gold p).feasible d x ∧
      ∀ t i, (∃ n : ℕ, d.volume i * x.demand t i = (↑(n+1) : ℝ)) ∧ 0 < x.radius t i :=
  (RankCost.convert d hd x).symm

theorem result (p : GParam) : PlanGraph.Equivalent (RankCost.reference p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x,(domain p d hd x).mpr hx,rfl,(RankCost.price d x).symm⟩
  · intro d hd x hx
    exact ⟨x,(domain p d hd x).mp hx,rfl,RankCost.price d x⟩
end R15
end
#print axioms R15.result
#check R15.result
