import Init

namespace Contract

structure Input where
  demandA : Nat
  demandB : Nat
  truckA : Nat
  droneA : Nat
  truckB : Nat
  droneB : Nat
  capacity : Nat
  deriving Repr

end Contract
