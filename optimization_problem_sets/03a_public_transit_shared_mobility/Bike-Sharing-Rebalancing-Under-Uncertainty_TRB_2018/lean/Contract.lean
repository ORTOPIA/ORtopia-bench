import Init

namespace Contract

structure Input where
  outbound : Int
  inbound : Int
  netDemand : Int
  shortage : Int
  excess : Int
  deriving Repr

end Contract
