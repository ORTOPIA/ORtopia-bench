import Init

namespace Contract

structure Input where
  previouslyOccupied : Nat
  occupied : Nat
  startsHere : Nat
  deriving Repr

end Contract
