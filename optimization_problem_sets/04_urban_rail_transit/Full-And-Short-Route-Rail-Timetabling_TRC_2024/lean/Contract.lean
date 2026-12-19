import Init

namespace Contract

structure Input where
  outbound : Nat
  inbound : Nat
  turnbacks : Nat
  trainsets : Nat
  fleet : Nat
  deriving Repr

end Contract
