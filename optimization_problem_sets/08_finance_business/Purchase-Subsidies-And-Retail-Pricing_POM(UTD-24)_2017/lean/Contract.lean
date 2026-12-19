import Init

namespace Contract

structure Input where
  capacity : Int
  demand : Int
  price : Int
  cost : Int
  subsidy : Int
  profit : Int
  deriving Repr

end Contract
