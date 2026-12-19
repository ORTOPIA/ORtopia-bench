import Init

namespace Contract

structure Input where
  firstAccepted : Nat
  secondAccepted : Nat
  reward : Nat
  deriving Repr

end Contract
