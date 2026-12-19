import Init

namespace Contract

structure Input where
  previous : Nat
  charge : Nat
  usage : Nat
  current : Nat
  deriving Repr

end Contract
