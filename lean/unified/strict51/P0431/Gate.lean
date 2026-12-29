import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Candidate431,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size431)
      (yourCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input size431) X (WholeReference.Plan size431)
      (WholeReference.Value size431) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size431)       (yourCandidate (SourceKernel.executable k indexedSheet)) :=
  checkedBridge (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
