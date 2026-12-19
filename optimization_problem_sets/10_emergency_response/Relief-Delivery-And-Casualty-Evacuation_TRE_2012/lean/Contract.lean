import Init

namespace Contract

structure Input where
  demandA : Nat
  demandB : Nat
  supply : Nat
  shortA : Nat
  shortB : Nat
  deriving Repr

end Contract
