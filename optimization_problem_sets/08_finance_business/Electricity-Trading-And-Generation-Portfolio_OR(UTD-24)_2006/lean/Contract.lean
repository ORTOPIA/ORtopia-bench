import Init

namespace Contract

structure Input where
  netHoldings : Int
  spot : Int
  generated : Int
  demand : Int
  deriving Repr

end Contract
