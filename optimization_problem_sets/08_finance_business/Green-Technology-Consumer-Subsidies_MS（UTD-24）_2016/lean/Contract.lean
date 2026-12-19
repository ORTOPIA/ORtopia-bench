import Init

namespace Contract

structure Input where
  quantity : Int
  meanA : Int
  meanB : Int
  target : Int
  deriving Repr

end Contract
