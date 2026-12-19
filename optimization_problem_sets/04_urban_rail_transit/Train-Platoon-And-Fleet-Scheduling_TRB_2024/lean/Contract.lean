import Init

namespace Contract

structure Input where
  startSlot : Nat
  duration : Nat
  nextSlot : Nat
  horizon : Nat
  deriving Repr

end Contract
