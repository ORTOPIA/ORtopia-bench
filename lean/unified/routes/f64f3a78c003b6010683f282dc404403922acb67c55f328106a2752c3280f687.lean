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
-- 题面按五种单价逐节点收费，原稿五类费用参数均声明非负，不包含负缺货成本。
def instanceOK {p : GParam} (d : Input p) :=
  (model p).accepts d ∧ Rescue.fees d
def corrected (p : GParam) := { model p with accepts := instanceOK }
theorem result (p : GParam) :
    PlanGraph.Equivalent (corrected p) (submitted p) ∧
    ∀ d : Input p, (∃ i, d.shortageCost i < 0) → ¬ (corrected p).accepts d := by
  refine ⟨effective p,?_⟩
  rintro d ⟨i,h⟩ hd
  exact (not_lt.mpr (hd.2.2.2.2.1 i)) h
end R15
end
#check R15.result
#print axioms R15.result

