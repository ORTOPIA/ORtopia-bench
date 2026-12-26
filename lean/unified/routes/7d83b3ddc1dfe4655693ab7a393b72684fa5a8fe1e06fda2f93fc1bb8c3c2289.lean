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
-- 原稿 initial 规定零时刻无配对，首个事件后才决策；choice 和 next_event 共同决定轨迹律。
theorem result (p : GParam) :
    PlanGraph.Equivalent (model p) (raw p) ∧
    ∀ d : GInput p, ∀ x : Run p,
      ((model p).feasible d x ↔ (raw p).feasible d (expand x)) ∧
      (model p).value d x = (raw p).value d (expand x) := by
  refine ⟨fullClaim p,?_⟩
  intro d x
  refine ⟨⟨forward d x,?_⟩,?_⟩
  · intro h
    have b := backward d (expand x) h
    rw [runLeft] at b
    exact b
  · exact ((exactGain d (expand x)).trans (congrArg ((gold p).value d) (runLeft x))).symm
end R15
end
#check R15.result
#print axioms R15.result

