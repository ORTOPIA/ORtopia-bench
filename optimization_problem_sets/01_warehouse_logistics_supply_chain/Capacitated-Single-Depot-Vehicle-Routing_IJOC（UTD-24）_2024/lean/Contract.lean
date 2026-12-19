import Init

namespace Contract

structure Input where
  demandA : Nat
  demandB : Nat
  capacity : Nat
  deriving Repr

end Contract
