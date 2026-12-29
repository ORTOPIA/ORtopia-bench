import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (m : P15Residual) (c : P15Price p15Two),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p15Two)
      (p15Candidate m c) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : ∀ c : P15Price p15Two, Manuscript.Separated (WholeReference.model p15Two) (fun i x v => i = p15DifferentPrices → (p15SourceRows c) x v) := by
  intro c
  exact Manuscript.lift _ _ (fun m => checkedBridge m c)
#print axioms checkedExecutable
