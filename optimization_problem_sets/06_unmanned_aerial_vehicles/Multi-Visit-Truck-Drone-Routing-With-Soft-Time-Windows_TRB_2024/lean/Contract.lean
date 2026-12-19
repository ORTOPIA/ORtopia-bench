import Init

namespace Contract

structure Input where
  served : Int
  incoming : Int
  outgoing : Int
  deriving Repr

end Contract
