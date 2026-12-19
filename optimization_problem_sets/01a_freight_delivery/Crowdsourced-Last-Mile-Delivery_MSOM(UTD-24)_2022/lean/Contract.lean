import Init

namespace Contract

structure Input where
  load : Nat
  probability : Nat
  margin : Nat
  scale : Nat
  deriving Repr

end Contract
