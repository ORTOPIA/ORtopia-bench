import Init

namespace Contract

structure Input where
  feature : Int
  denom : Int
  lowerSum : Int
  updated : Int
  deriving Repr

end Contract
