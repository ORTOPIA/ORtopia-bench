import Init

namespace Contract

structure Input where
  inventory : Int
  fare : Int
  offsetNow : Int
  offsetNext : Int
  slopeNow : Int
  slopeNext : Int
  deriving Repr

end Contract
