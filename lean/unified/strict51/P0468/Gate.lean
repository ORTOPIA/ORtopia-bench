import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Joint468.SubmissionModel Queue468.Ω,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (q468_parameter Queue468.Ω))
      (Bound.restrict m Queue468.sourceLimits) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model (q468_parameter Queue468.Ω)) Queue468.sourceLimits := sourceSeparation468
#print axioms checkedExecutable
