import Init

namespace Contract

structure Input where
  openSite : Int
  sizeA : Int
  amountA : Int
  sizeB : Int
  amountB : Int
  capacity : Int
  deriving Repr

end Contract
