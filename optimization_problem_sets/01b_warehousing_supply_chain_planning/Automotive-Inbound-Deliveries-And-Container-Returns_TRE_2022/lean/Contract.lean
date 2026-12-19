import Init

namespace Contract

structure Input where
  previous : Nat
  received : Nat
  safetyStock : Nat
  firstPeriod : Nat
  endingStock : Nat
  deriving Repr

end Contract
