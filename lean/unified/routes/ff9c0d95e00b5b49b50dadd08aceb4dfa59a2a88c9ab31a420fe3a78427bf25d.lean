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
-- 恢复路线须在时域内结束，原稿包含空闲路线。晚于恢复时域可用的飞机不能执行班次。
open FlightBridge
theorem result (p : GParam) :
    PlanGraph.Equivalent (model p) (converted p) ∧
    ∀ d : GInput p, (model p).accepts d →
      (converted p).accepts d ∧
      ∀ (x : GPlan (extended p)) s a,d.horizon s < d.ready s a →
        (down d x).route s a = none := by
  refine ⟨universal p,?_⟩
  intro d hd
  refine ⟨ready d hd,?_⟩
  intro x s a h
  simp [down,not_le.mpr h]
end R15
end
#check R15.result
#print axioms R15.result

