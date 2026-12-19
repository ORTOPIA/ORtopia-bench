import Init

namespace Contract

structure Input where
  attractionA : Nat
  attractionB : Nat
  attractionScale : Nat
  probNumerator : Nat
  probDenominator : Nat
  deriving Repr

end Contract
