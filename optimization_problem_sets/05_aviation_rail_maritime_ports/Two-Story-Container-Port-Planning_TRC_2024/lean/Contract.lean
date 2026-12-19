import Init

namespace Contract

structure Input where
  upperLevel : Int
  lowerLevel : Int
  totalCranes : Int
  periodLimit : Int
  deriving Repr

end Contract
