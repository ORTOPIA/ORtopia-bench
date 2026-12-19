import Init

namespace Contract

structure Input where
  arrival : Nat
  start : Nat
  finish : Nat
  nextDeparture : Nat
  period : Nat
  active : Nat
  deriving Repr

end Contract
