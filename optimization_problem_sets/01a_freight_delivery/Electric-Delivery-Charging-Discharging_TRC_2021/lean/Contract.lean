import Init

namespace Contract

structure Input where
  charging : Nat
  discharging : Nat
  visited : Nat
  deriving Repr

end Contract
