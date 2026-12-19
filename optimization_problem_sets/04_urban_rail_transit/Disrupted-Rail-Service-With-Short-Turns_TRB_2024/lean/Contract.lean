import Init

namespace Contract

structure Input where
  previous : Nat
  departure : Nat
  headway : Nat
  deriving Repr

end Contract
