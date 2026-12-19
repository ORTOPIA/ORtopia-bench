import Init

namespace Contract

structure Input where
  guaranteed : Nat
  spot : Nat
  denominator : Nat
  deriving Repr

end Contract
