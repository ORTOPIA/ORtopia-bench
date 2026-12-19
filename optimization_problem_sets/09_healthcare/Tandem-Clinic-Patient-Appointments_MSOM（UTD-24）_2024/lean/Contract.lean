import Init

namespace Contract

structure Input where
  releasedA : Nat
  startA : Nat
  releasedB : Nat
  startB : Nat
  waiting : Nat
  deriving Repr

end Contract
