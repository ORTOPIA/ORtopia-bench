import Init

namespace Contract

structure Input where
  firstTotal : Nat
  secondTotal : Nat
  firstSize : Nat
  secondSize : Nat
  grid : Nat
  deriving Repr

end Contract
