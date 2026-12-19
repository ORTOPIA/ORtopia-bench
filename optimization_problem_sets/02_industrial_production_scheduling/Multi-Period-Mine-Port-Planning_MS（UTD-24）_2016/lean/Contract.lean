import Init

namespace Contract

structure Input where
  trainTonnage : Nat
  allocationA : Nat
  allocationB : Nat
  portCapacity : Nat
  deriving Repr

end Contract
