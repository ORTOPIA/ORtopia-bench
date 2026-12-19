import Init

namespace Contract

structure Input where
  totalProfit : Int
  timeRate : Int
  duration : Int
  fixedCost : Int
  contribution : Int
  deriving Repr

end Contract
