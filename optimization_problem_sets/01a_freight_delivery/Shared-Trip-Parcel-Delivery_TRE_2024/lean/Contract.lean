import Init

namespace Contract

structure Input where
  lastDrop : Int
  lastLeg : Int
  driverArrival : Int
  deadline : Int
  deriving Repr

end Contract
