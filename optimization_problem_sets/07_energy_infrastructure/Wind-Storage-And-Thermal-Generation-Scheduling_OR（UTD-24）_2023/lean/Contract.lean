import Init

namespace Contract

structure Input where
  current : Nat
  previous : Nat
  charging : Nat
  discharging : Nat
  deriving Repr

end Contract
