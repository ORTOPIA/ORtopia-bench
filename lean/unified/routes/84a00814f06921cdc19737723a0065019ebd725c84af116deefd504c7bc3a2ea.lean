import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem different : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨d,hd,x,hl,hn⟩ := SelfHistory.afterProjection 0
  obtain ⟨y,hf,hy,_⟩ := ((h _).2 d hd x _).mpr ⟨(x,_),hl.1,rfl,rfl⟩
  change y = x at hy
  exact hn (hy ▸ hf)
end R14
end
#print axioms R14.different
#check R14.different

