import Init

namespace Contract

structure Input where
  arrivalTime : Nat
  distance : Nat
  speedLimit : Nat
  delay : Nat
  deriving Repr

end Contract
