import Lean
namespace FleetContinuationBoundary

/-- One vehicle can be sent to either destination at zero immediate cost.
The supplied unit slopes alone reverse which feasible dispatch is cheaper. -/
private def stageCost (slopeA slopeB : Int) (sendToB : Bool) : Int :=
  if sendToB then slopeB else slopeA

theorem unspecifiedTerminalSlopesCanReverseDispatch :
    stageCost 0 1 false < stageCost 0 1 true ∧
    stageCost 1 0 true < stageCost 1 0 false := by decide

end FleetContinuationBoundary
