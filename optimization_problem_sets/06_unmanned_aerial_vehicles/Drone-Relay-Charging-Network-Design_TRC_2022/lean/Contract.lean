import Init

namespace Contract

structure Input where
  outgoing : Int
  incoming : Int
  enabled : Int
  deriving Repr

end Contract
