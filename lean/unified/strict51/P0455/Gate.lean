import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (E X D : Type)
    (k : SourceKernel.Contract (Market455.Original E) X (WholeReference.Plan p455Parameter)
      (WholeReference.Value p455Parameter) D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p455Parameter)
      (Market455.transport Market455.project
        (SourceKernel.executable (Market455.interpret Market455.project k) indexedSheet)) := strictResult
#print axioms checkedBridge
