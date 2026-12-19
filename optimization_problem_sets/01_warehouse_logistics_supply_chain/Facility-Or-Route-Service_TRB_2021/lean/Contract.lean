import Init

namespace Contract

structure Input where
  customerDemand : Nat
  routeDemand : Nat
  direct : Nat
  routeUsed : Nat
  capacity : Nat
  opened : Nat
  deriving Repr

end Contract
