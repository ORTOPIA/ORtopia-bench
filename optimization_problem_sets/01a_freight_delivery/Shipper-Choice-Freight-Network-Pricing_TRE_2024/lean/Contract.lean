import Init

namespace Contract

structure Input where
  frequency : Int
  multiplier : Int
  allocated : Int
  deriving Repr

end Contract
