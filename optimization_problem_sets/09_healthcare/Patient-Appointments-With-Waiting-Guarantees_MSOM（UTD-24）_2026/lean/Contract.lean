import Init

namespace Contract

structure Input where
  idle : Int
  appointment : Int
  priorCompletion : Int
  deriving Repr

end Contract
