import Init

namespace Contract

structure Input where
  quantity : Nat
  demand : Nat
  capacity : Nat
  leaves : Nat
  deriving Repr

end Contract
