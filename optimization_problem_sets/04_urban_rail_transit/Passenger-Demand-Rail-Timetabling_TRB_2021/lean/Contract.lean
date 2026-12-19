import Init

namespace Contract

structure Input where
  previous : Nat
  departure : Nat
  horizon : Nat
  minGap : Nat
  maxGap : Nat
  deriving Repr

end Contract
