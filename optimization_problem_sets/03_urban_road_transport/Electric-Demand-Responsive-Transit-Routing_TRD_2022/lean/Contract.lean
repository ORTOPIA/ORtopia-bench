import Init

namespace Contract

structure Input where
  selectedA : Nat
  selectedB : Nat
  sizeA : Nat
  sizeB : Nat
  capacity : Nat
  deriving Repr

end Contract
