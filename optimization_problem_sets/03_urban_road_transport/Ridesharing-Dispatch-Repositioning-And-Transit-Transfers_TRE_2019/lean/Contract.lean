import Init

namespace Contract

structure Input where
  prevSlot : Int
  currSlot : Int
  denom : Int
  deriving Repr

end Contract
