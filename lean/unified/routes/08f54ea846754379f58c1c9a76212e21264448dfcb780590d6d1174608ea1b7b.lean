import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 一条行程起点净流出一，终点净流入一，原稿 endpoints 明确要求两点不同。
def corrected (p : GParam) := {model p with
  accepts := fun d => (model p).accepts d ∧ (∀ r,d.origin r ≠ d.dest r)}
theorem result (p : GParam) : PlanGraph.Equivalent (corrected p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    obtain ⟨a,b,c⟩ := effective p d hd.2 x
    exact ⟨x,a.mp hx,b.symm,c.symm⟩
  · intro d hd x hx
    obtain ⟨a,b,c⟩ := effective p d hd.2 x
    exact ⟨x,a.mpr hx,b,c⟩
end R15
end
#check R15.result
#print axioms R15.result

