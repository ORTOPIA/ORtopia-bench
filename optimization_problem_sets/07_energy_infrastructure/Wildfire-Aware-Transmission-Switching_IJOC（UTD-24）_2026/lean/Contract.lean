import Init

namespace Contract

structure Input where
  lower : Int
  upper : Int
  flow : Int
  switched : Int
  deriving Repr

end Contract
