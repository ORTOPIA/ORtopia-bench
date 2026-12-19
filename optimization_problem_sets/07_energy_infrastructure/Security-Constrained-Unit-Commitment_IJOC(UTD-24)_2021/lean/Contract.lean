import Init

namespace Contract

structure Input where
  outputA : Nat
  outputB : Nat
  demand : Nat
  reserveA : Nat
  reserveB : Nat
  required : Nat
  deriving Repr

end Contract
