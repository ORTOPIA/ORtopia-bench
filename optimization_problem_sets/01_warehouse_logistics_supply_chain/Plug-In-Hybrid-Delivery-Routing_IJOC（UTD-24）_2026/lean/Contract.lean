import Init

namespace Contract

structure Input where
  demand : Int
  capacity : Int
  departingArcs : Int
  deriving Repr

end Contract
