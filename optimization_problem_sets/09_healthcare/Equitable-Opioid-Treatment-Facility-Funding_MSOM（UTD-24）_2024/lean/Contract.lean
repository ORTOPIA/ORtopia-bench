import Init

namespace Contract

structure Input where
  facilityCount : Int
  allowance : Int
  overBudget : Int
  deriving Repr

end Contract
