import Init

namespace Contract

structure Input where
  memory : Int
  den : Int
  reference : Int
  price : Int
  nextRef : Int
  deriving Repr

end Contract
