import Proof
-- status: decoder
-- scope: 按持续期第 1 天和第 0 个下标双向平移。所有参考输入和计划直接对应，原公式不变。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open WholeReference
open scoped BigOperators
noncomputable section
open Ports
def back {p : GParam} (d : GInput p) : GInput p :=
  {d with upper := fun i j t => d.upper i j (t+1), lower := fun i j t => d.lower i j (t+1)}
theorem restoresInput {p : GParam} (d : GInput p) : back (oneBased d) = d := by
  cases d
  simp [back,oneBased]
theorem R14 : ∀ p : GParam, (∀ d : GInput p, back (oneBased d) = d) ∧
    ((model p).sense = (submitted p).sense ∧ ∀ d : GInput p, (model p).accepts d →
    ∀ plan v, PlanGraph.Reachable (model p) d plan v ↔
      PlanGraph.Reachable (submitted p) (oneBased d) plan v) := by
  intro p
  exact ⟨restoresInput,rfl,fun d h plan v => (fullClaim p).2 d h plan v⟩
end
#print axioms R14
#check R14

