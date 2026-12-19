import Init

namespace Contract

structure Input where
  sameType : Nat
  crossBelow : Nat
  crossAbove : Nat
  available : Nat
  deriving Repr

end Contract
