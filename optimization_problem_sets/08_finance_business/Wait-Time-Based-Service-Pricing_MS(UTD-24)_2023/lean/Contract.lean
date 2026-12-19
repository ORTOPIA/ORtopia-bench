import Init

namespace Contract

structure Input where
  utility : Int
  payment : Int
  waiting : Int
  deriving Repr

end Contract
