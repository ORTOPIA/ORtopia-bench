import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem decoded : ∀ p : GParam, ∃ f : (d : GInput p) → (submitted p).Raw d → GPlan p,
    PlanGraph.Equivalent (WholeReference.model p) {submitted p with observe := f} :=
   fun p => ⟨fun _ x => ⟨x.1,x.2.1,x.2.2⟩, verifiedAcross p⟩
end R14
end
#print axioms R14.decoded
#check R14.decoded

