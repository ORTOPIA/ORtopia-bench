import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P516Residual,
    ¬ PlanGraph.Strict.AllFeasible
      (WholeReference.model p516Parameter) (p516WrittenModel m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p516Parameter) p516WrittenRows := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
