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
-- 原稿 arrivals 由各类累积强度驱动计数，按真实到达次序、当时库存和已揭示事件推荐。
theorem result (p : GParam) :
    PlanGraph.Equivalent (model p) (rawWithTape p) ∧
    ∀ d : GInput p, (model p).accepts d → ∀ x : Run p,
      ((model p).feasible d x ↔ (rawWithTape p).feasible d x) ∧
      ((rawWithTape p).feasible d x → (model p).value d x = (rawWithTape p).value d x) := by
  refine ⟨rawTapeEquivalent p,?_⟩
  intro d hd x
  have e : (rawWithTape p).feasible d x ↔ (raw p).feasible d x := by
    simp only [rawWithTape,sameHistory]
    rfl
  exact ⟨(sameRules d hd x).trans e.symm,fun h => reward d x hd.1.le (e.mp h)⟩
end R15
end
#check R15.result
#print axioms R15.result

