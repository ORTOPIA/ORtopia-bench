import Init

namespace Contract

structure Input where
  emptyMoves : Nat
  loadedMoves : Nat
  available : Nat
  deriving Repr

end Contract
