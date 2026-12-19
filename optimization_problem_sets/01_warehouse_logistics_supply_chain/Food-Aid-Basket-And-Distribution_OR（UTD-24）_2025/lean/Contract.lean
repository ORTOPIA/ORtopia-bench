import Init

namespace Contract

structure Input where
  nutrientA : Nat
  amountA : Nat
  nutrientB : Nat
  amountB : Nat
  need : Nat
  deriving Repr

end Contract
