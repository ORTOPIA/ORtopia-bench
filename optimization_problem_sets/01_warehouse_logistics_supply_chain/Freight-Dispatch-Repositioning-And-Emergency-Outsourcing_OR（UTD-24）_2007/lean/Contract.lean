import Init

namespace Contract

structure Input where
  dispatchFirst : Int
  dispatchSecond : Int
  startingResources : Int
  deriving Repr

end Contract
