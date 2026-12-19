import Init

namespace Contract

structure Input where
  theta : Int
  price : Int
  scale : Int
  cdfNum : Int
  cdfDen : Int
  deriving Repr

end Contract
