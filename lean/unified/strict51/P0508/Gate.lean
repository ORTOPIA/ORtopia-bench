import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P508Model, ∀ e : P508Expectation,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p508Param)
      (p508Candidate m e) := strictResult
#print axioms checkedBridge
def constantExpectation508 : P508Expectation :=
  ⟨fun _ f => f (fun _ => p508Start), fun _ _ => rfl⟩
theorem checkedExecutable {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input p508Param) X
    (WholeReference.Plan p508Param) (WholeReference.Value p508Param) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p508Param)
      (p508Candidate (SourceKernel.executable k indexedSheet) constantExpectation508) :=
  checkedBridge (SourceKernel.executable k indexedSheet) constantExpectation508
#print axioms checkedExecutable
