import Init

namespace Contract

structure Input where
  stock : Int
  demand : Int
  sold : Int
  deriving Repr

end Contract
