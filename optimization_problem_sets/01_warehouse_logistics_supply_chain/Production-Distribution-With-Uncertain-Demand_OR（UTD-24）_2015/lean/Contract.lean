import Init

namespace Contract

structure Input where
  shipmentA : Nat
  shipmentB : Nat
  capacity : Nat
  visitDepot : Nat
  deriving Repr

end Contract
