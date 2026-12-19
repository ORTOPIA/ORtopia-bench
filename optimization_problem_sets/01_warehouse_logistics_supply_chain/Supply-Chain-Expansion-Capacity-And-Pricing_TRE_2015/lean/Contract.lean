import Init

namespace Contract

structure Input where
  previous : Nat
  plantsIn : Nat
  warehousesIn : Nat
  current : Nat
  customersOut : Nat
  warehousesOut : Nat
  deriving Repr

end Contract
