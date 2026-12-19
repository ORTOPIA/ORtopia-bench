import Init

namespace Contract

structure Input where
  shipment : Nat
  demand : Nat
  fulfilledPct : Nat
  deriving Repr

end Contract
