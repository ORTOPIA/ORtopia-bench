import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (p : Parameter) (e : P510PublicEnvironment p)
    (m : P510Residual p),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (p510ScreenCandidate p e m) := strictResult
#print axioms checkedBridge
def concrete510 : P510PublicEnvironment p510Parameter :=
  ⟨p510Environment, fun _ => True.intro⟩
theorem checkedExecutable :
    Manuscript.Separated (WholeReference.model p510Parameter)
      (fun i x v => i = p510Input → p510ScreenRows p510Parameter p510Input x v) := by
  exact Manuscript.lift _ _ (checkedBridge p510Parameter concrete510)
#print axioms checkedExecutable
