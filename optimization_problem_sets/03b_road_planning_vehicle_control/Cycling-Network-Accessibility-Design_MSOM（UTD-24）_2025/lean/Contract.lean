import Init

namespace Contract

structure Input where
  flowNum : Int
  flowDen : Int
  upgraded : Int
  deriving Repr

end Contract
