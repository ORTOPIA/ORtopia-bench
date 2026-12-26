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
-- 原稿将时间价值、可靠性价值及运输和不可靠行驶时间列为非负。
def nonnegative {p : GParam} (d : Input p) :=
  (∀ k,0 ≤ d.timeValue k ∧ 0 ≤ d.reliabilityValue k) ∧
  (∀ k l,0 ≤ d.travel k l ∧ 0 ≤ d.unreliable k l)
def corrected (p : GParam) := { model p with
  accepts := fun d => (model p).accepts d ∧ nonnegative d }
theorem derive {p : GParam} {d : Input p} (h : nonnegative d) : Freight.Charges d :=
  ⟨fun k => (h.1 k).1,fun k l => add_nonneg (mul_nonneg (h.1 k).1 (h.2 k l).1)
      (mul_nonneg (h.1 k).2 (h.2 k l).2)⟩
theorem result (p : GParam) : PlanGraph.Equivalent (corrected p) (submitted p) :=
  ⟨rfl,fun d hd => (effective p).2 d ⟨hd.1,derive hd.2⟩⟩
end R15
end
#check R15.result
#print axioms R15.result

