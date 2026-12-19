import Init

namespace Contract

structure Input where
  uninformed : Int
  high : Int
  low : Int
  cost : Int
  deriving Repr

end Contract
