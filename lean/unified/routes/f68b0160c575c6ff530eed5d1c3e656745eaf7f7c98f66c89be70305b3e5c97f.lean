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
-- 中文题面明确要求所有请求送达，原稿 delivery 写成任意请求集合的出割约束。
theorem result (p : GParam) :
    PlanGraph.Equivalent (delivered p) (submitted p) ∧
    ∀ d : GInput p, (model p).accepts d →
    ∀ (x : GPlan p) (m : ℝ), (submitted p).feasible d (x,m) →
      ∀ k i, 0 < served x k i → Reaches x k i := by
  refine ⟨fullClaim p,?_⟩
  intro d hd x m hm
  obtain ⟨y,hy,hp,_⟩ := ((fullClaim p).2 d hd x _).mpr ⟨_,hm,rfl,rfl⟩
  change y=x at hp
  subst y
  exact hy.2
end R15
end
#check R15.result
#print axioms R15.result

