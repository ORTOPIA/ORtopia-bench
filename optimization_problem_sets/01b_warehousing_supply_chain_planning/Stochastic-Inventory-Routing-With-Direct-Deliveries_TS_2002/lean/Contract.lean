import Init

namespace Contract

structure Input where
  tripA : Int
  tripB : Int
  countA : Int
  countB : Int
  fleet : Int
  horizon : Int
  deriving Repr

end Contract
