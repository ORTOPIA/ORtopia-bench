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
-- 题面明确每车到站电量与补电之和不得超过一百。
theorem result (p : GParam) :
    PlanGraph.Equivalent (electric p) (submitted p) ∧
    ∀ d : GInput p, (model p).accepts d →
    ∀ x : GPlan p,(submitted p).feasible d x → ∀ b, d.soc b+x.addedSOC b ≤ 100 :=
  ⟨allBuses p,fun d hd x hx => ((same d hd x).mp hx).2⟩
end R15
end
#check R15.result
#print axioms R15.result

