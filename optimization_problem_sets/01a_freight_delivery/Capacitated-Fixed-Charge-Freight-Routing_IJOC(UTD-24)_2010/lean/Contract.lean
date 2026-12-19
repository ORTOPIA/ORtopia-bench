import Init

namespace Contract

structure Input where
  demandA : Nat
  demandB : Nat
  usesA : Nat
  usesB : Nat
  capacity : Nat
  enabled : Nat
  deriving Repr

end Contract
