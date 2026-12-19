import Init

namespace Contract

structure Input where
  stops : Int
  minimum : Int
  maximum : Int
  dwell : Int
  deriving Repr

end Contract
