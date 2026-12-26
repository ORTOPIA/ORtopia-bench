import Boundary
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Pipeline PipelineInitializationScopes
def reference (p : GParam) :=
  {general p with observe := fun d x => complete ((general p).observe d x)}
def corrected (p : GParam) :=
  {submitted p with
    Raw := fun d => (submitted p).Raw (stock d)
    feasible := fun d => (submitted p).feasible (stock d)
    observe := fun d x => complete ((submitted p).observe (stock d) x)
    value := fun d => (submitted p).value (stock d)}
theorem result (p : GParam) :
    Equivalent (reference p) (corrected p) ∧
    Equivalent {reference p with accepts := (gold p).accepts} (corrected p) ∧
    ∀ (x : GPlan p) t s, valid s → (complete x).orders t s = x.orders t s := by
  have eq : Equivalent (reference p) (corrected p) := emptyStart p
  exact ⟨eq,⟨eq.1,fun d h => eq.2 d h.1⟩,fun _ _ _ h => if_pos h⟩
end R15
end
#check R15.result
#print axioms R15.result
