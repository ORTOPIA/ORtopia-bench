import Init

namespace Contract

structure Input where
  currentCoef : Int
  current : Int
  previousCoef : Int
  previous : Int
  rhs : Int
  deriving Repr

end Contract
