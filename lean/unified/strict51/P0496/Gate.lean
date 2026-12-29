import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (P : Set ℝ) (X D : Type) (k : History496.Residual X D),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ())
      (SourceKernel.source (History496.mapped P k) namedSheet) := strictResult
#print axioms checkedBridge
theorem checkedExecutable (P : Set ℝ) (X D : Type)
    (k : History496.Residual X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ())
      (SourceKernel.executable (History496.mapped P k) indexedSheet) := by
  rw [← checkedSlots, SourceKernel.equivalentModel]
  exact checkedBridge P X D k
#print axioms checkedExecutable
