import Init

namespace Contract

structure Input where
  earliest : Int
  pickup : Int
  waitLimit : Int
  deriving Repr

end Contract
