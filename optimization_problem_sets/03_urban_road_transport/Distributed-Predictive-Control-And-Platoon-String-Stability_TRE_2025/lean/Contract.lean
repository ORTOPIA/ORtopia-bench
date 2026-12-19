import Init

namespace Contract

structure Input where
  stateTerm : Int
  inputTerm : Int
  nextState : Int
  deriving Repr

end Contract
