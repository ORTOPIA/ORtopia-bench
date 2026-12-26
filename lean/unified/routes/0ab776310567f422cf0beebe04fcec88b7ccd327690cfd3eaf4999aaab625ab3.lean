import Proof
open FlightBridge WholeReference
set_option autoImplicit false
namespace Original80
-- idle in the manuscript, without the extended airport conversion.
theorem result {p : GParam} (d : GInput p)
    (idle : ∀ s a, d.ready s a ≤ d.horizon s) (x : GPlan p) :
    ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
    (gold p).value d x = (submitted p).value d x :=
  ⟨sameFlights d x (fun s a _ => idle s a),sameAirCost p d x⟩
end Original80
#check Original80.result
#print axioms Original80.result
