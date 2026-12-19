import Init

namespace Contract

structure Input where
  share : Int
  total : Int
  unitWholesale : Int
  unitCost : Int
  capacity : Int
  retailer : Int
  supplier : Int
  deriving Repr

end Contract
