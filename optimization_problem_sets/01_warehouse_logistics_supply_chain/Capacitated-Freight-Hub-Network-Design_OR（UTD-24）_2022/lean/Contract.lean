import Init

namespace Contract

structure Input where
  volumeA : Nat
  volumeB : Nat
  assignA : Nat
  assignB : Nat
  capacity : Nat
  opened : Nat
  deriving Repr

end Contract
