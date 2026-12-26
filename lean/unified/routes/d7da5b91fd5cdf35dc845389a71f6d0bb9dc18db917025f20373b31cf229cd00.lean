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
-- 原稿 off 对全部状态量化，题面明确不可用发电机出力为零，各模式电压区间和事故自身约束同时适用。
theorem canonical {p : GParam} (d : GInput p) (x : GPlan p) :
    mask d (mask d x) = mask d x := by
  simp only [mask]
  congr 1 <;> funext <;> split_ifs <;> rfl
theorem result (p : GParam) :
    PlanGraph.Equivalent (statement p) (effective p) ∧
    ∀ d : GInput p,(model p).accepts d →
      ∀ x : GPlan p, (submitted p).feasible d x ↔
        (statement p).feasible d (mask d x) :=
  ⟨fullClaim p,fun d hd x => exactGraph d hd x⟩
end R15
end
#check R15.result
#print axioms R15.result

