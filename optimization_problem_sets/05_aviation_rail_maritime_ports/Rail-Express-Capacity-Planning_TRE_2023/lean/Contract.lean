import Init

namespace Contract

structure Input where
  loaded : Nat
  originalCapacity : Nat
  unitCapacity : Nat
  configured : Nat
  converted : Nat
  deriving Repr

end Contract
