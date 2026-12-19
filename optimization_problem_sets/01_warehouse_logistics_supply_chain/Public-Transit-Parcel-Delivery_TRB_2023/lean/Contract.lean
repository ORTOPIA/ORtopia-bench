import Init

namespace Contract

structure Input where
  stopCost : Int
  lineCost : Int
  fleetCost : Int
  openStop : Int
  openLine : Int
  openFleet : Int
  budget : Int
  deriving Repr

end Contract
