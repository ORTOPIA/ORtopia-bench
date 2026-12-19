import Init

namespace Contract

structure Input where
  price : Int
  forecast : Int
  markup : Int
  xi : Int
  budget : Int
  deriving Repr

end Contract
