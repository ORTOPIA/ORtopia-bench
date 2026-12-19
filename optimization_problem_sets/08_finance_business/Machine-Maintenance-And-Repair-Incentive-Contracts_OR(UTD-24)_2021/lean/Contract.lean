import Init

namespace Contract

structure Input where
  jump : Int
  threshold : Int
  promise : Int
  deriving Repr

end Contract
