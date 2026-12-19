import Init

namespace Contract

structure Input where
  effective : Int
  concentration : Int
  threshold : Int
  bound : Int
  switchOn : Int
  deriving Repr

end Contract
