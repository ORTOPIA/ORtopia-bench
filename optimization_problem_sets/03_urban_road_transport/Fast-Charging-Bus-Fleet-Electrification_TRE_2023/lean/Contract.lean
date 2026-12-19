import Init

namespace Contract

structure Input where
  installed : Nat
  connectedA : Nat
  connectedB : Nat
  deriving Repr

end Contract
