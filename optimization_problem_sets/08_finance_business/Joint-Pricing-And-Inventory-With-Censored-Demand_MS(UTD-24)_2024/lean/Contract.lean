import Init

namespace Contract

structure Input where
  demand : Int
  level : Int
  sold : Int
  deriving Repr

end Contract
