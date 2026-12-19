import Init

namespace Contract

structure Input where
  energyA : Nat
  energyB : Nat
  usesA : Nat
  usesB : Nat
  allowance : Nat
  deriving Repr

end Contract
