import Init

namespace Contract

structure Input where
  visitsA : Nat
  visitsB : Nat
  selectsA : Nat
  selectsB : Nat
  deriving Repr

end Contract
