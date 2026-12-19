import Init

namespace Contract

structure Input where
  stock : Int
  arrival : Int
  demand : Int
  lost : Int
  deriving Repr

end Contract
