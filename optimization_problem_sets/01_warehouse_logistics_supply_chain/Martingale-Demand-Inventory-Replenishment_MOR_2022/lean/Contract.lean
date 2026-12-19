import Init

namespace Contract

structure Input where
  stock : Nat
  demand : Nat
  backlogCost : Nat
  reported : Nat
  deriving Repr

end Contract
