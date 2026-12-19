import Init

namespace Contract

structure Input where
  totalRows : Nat
  freeRows : Nat
  newRows : Nat
  deriving Repr

end Contract
