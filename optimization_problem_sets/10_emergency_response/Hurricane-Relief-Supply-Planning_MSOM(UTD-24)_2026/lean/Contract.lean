import Init

namespace Contract

structure Input where
  parentStock : Int
  dispatched : Int
  produced : Int
  childStock : Int
  deriving Repr

end Contract
