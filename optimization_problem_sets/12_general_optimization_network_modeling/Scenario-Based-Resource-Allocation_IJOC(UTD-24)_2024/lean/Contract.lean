import Init

namespace Contract

structure Input where
  costA : Int
  unitsA : Int
  costB : Int
  unitsB : Int
  target : Int
  deriving Repr

end Contract
