import Init

namespace Contract

structure Input where
  partyA : Nat
  partyB : Nat
  assignedA : Nat
  assignedB : Nat
  load : Nat
  capacity : Nat
  deriving Repr

end Contract
