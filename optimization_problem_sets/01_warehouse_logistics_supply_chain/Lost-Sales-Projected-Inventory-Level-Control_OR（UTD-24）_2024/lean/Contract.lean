import Init

namespace Contract

structure Input where
  demand : Int
  stock : Int
  lost : Int
  deriving Repr

end Contract
