import Init

namespace Contract

structure Input where
  previous : Nat
  stored : Nat
  charging : Nat
  generation : Nat
  deriving Repr

end Contract
