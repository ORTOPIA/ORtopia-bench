import Init

namespace Contract

structure Input where
  priorStart : Int
  priorDuration : Int
  nextStart : Int
  deriving Repr

end Contract
