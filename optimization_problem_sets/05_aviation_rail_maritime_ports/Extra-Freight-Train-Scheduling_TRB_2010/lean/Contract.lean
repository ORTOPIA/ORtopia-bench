import Init

namespace Contract

structure Input where
  selected : Nat
  departure : Nat
  arrival : Nat
  runtime : Nat
  deriving Repr

end Contract
