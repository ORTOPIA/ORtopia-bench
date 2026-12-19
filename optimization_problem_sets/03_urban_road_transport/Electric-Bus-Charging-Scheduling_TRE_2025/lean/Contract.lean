import Init

namespace Contract

structure Input where
  selected : Nat
  successor : Nat
  predecessor : Nat
  tripUse : Nat
  deadhead : Nat
  deriving Repr

end Contract
