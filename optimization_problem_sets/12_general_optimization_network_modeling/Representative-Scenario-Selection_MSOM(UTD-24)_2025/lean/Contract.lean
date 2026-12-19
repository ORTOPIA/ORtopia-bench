import Init

namespace Contract

structure Input where
  sample : Int
  reprA : Int
  reprB : Int
  weightA : Int
  weightB : Int
  scale : Int
  costNumerator : Int
  deriving Repr

end Contract
