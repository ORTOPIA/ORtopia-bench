import Init

namespace Contract

structure Input where
  stock : Int
  value : Int
  price : Int
  nextStock : Int
  deriving Repr

end Contract
