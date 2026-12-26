import Proof
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面要求时间需求精确等于所述需求最大值，插头数取时间与车辆需求较小者。
open Statement
theorem result (p : GParam) :
    PlanGraph.Equivalent (Statement.exactTime p) (submitted p) ∧
    ∀ (d : GInput p) (z : Statement.Vars p),
      (submitted p).feasible d z → Statement.Extremes d z := by
  refine ⟨Statement.fullStatement p,?_⟩
  intro d z h
  exact Statement.extrema d z ((Statement.sameRules d z).mp h).2.2.2.1
end R15
end
#check R15.result
#print axioms R15.result

