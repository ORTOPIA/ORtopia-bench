import Init

namespace Contract

structure Input where
  discountNum : Int
  discountDen : Int
  massNum : Int
  massDen : Int
  deriving Repr

end Contract
