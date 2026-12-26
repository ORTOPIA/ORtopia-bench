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
-- 题面每个充电站同时是车场，原稿 depotEnergy 仅对允许的车场到服务接续及车型取遍。
theorem result (p : GParam) :
    PlanGraph.Equivalent (permitted p) (effective p) ∧
    ∀ d : GInput p, (permitted p).accepts d →
      ∀ x : GPlan p, (submitted p).feasible d x ↔
        (permitted p).feasible d (mask d x) :=
  ⟨permittedClaim p, fun d hd x => permittedSame d hd.2 x⟩
end R15
end
#check R15.result
#print axioms R15.result

