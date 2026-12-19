import Init

namespace Contract

structure Input where
  unitCost : Int
  cashPrice : Int
  tradePrice : Int
  denom : Int
  deriving Repr

end Contract
