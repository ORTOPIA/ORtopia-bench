import Init

namespace Contract

structure Input where
  before : Int
  pickup : Int
  afterStop : Int
  deriving Repr

end Contract
