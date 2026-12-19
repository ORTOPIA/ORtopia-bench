import Init

namespace Contract

structure Input where
  massA : Nat
  massB : Nat
  epsilon : Nat
  scale : Nat
  metA : Nat
  metB : Nat
  deriving Repr

end Contract
