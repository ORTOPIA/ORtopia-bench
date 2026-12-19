import Init

namespace Contract

structure Input where
  originCount : Nat
  destinationCount : Nat
  destinationSlots : Nat
  deriving Repr

end Contract
