import Init

namespace Contract

structure Input where
  online : Int
  minimum : Int
  maximum : Int
  generation : Int
  deriving Repr

end Contract
