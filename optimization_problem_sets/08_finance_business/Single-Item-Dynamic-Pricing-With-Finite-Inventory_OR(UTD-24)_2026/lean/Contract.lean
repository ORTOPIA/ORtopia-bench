import Init

namespace Contract

structure Input where
  price : Nat
  purchaseProbability : Nat
  denominator : Nat
  deriving Repr

end Contract
