import Init

namespace Contract

structure Input where
  opening : Int
  delivered : Int
  demand : Int
  closing : Int
  deriving Repr

end Contract
