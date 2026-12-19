import Init

namespace Contract

structure Input where
  pathFlow : Nat
  outside : Nat
  competitor : Nat
  competitive : Nat
  demand : Nat
  deriving Repr

end Contract
