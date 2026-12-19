import Init

namespace Contract

structure Input where
  originTime : Nat
  destinationTime : Nat
  travel : Nat
  bigM : Nat
  vehicleA : Nat
  vehicleB : Nat
  deriving Repr

end Contract
