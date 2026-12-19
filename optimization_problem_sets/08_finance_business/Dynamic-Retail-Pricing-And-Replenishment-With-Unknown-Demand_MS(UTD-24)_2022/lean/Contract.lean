import Init

namespace Contract

structure Input where
  previous : Int
  orderUpTo : Int
  demand : Int
  successor : Int
  deriving Repr

end Contract
