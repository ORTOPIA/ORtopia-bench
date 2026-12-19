import Init

namespace Contract

structure Input where
  servesA : Int
  selectedA : Int
  servesB : Int
  selectedB : Int
  canceled : Int
  deriving Repr

end Contract
