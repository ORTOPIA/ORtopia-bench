import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Forecast
def chargeFile (p : GParam) := original p
theorem result (p : GParam) :
    Equivalent (gold p) (chargeFile p) ∧
    (chargeFile R14.p).feasible R14.d (readout R14.route) ∧
    (chargeFile R14.p).value R14.d (readout R14.route) = 1 :=
  ⟨effective p,(same _ _).mp R14.feasible,(price R14.d R14.route).symm.trans R14.costOne⟩
end R15
end
#check R15.result
#print axioms R15.result
