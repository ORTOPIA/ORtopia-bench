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
-- 题面要求先行驶取客段再行驶送客段，原稿 pathOrder 排除孤立环。
def corrected (p : GParam) := {model p with
  feasible := fun d x => (model p).feasible d x ∧ OrderedPath p d x}
theorem result (p : GParam) :
    PlanGraph.Equivalent (corrected p) (submitted p) ∧
    ∀ d : GInput p, (model p).accepts d → ∀ x : GPlan p,
      (submitted p).feasible d x → ∀ k a,
        ¬Relation.TransGen (fun i j => d.arc i j=true ∧ x.takes i j k=true) a a := by
  constructor
  · apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      have h := reverse47 p d x hd hx.1 hx.2
      exact ⟨x,h,rfl,(masked47 p d x h).2.2.symm⟩
    · intro d hd x h
      exact ⟨x,(fullClaim p d hd x).mp h,rfl,(masked47 p d x h).2.2⟩
  · intro d hd x h
    exact (routeCharacterization p d x).mp ((fullClaim p d hd x).mp h).2
end R15
end
#check R15.result
#print axioms R15.result

