import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (X D : Type)
    (k : SourceKernel.Contract (WholeReference.Input Ambulance526.param) X
      (WholeReference.Plan Ambulance526.param) (WholeReference.Value Ambulance526.param) D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model Ambulance526.param)
      (SourceKernel.executable (Ambulance526.interpret k) indexedSheet) := strictResult
#print axioms checkedBridge
