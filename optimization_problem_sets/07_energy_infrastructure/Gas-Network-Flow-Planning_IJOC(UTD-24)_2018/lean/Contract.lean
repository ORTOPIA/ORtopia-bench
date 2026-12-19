import Init

namespace Contract

structure Input where
  outflow : Int
  inflow : Int
  injection : Int
  deriving Repr

end Contract
