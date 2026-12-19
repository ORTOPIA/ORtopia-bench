import Init

namespace Contract

structure Input where
  current : Nat
  previous : Nat
  ramp : Nat
  startupRamp : Nat
  previousOn : Nat
  started : Nat
  deriving Repr

end Contract
