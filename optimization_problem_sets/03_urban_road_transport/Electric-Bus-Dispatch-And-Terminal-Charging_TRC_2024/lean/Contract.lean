import Init

namespace Contract

structure Input where
  target : Int
  dispatchFlags : Int
  deviation : Int
  deriving Repr

end Contract
