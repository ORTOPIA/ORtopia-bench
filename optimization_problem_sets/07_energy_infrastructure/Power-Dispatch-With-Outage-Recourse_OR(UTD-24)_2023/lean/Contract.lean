import Init

namespace Contract

/-- One outage, in a common integer unit for this row-level example only. -/
structure Input where
  failedOutput : Nat
  baseResponder : Nat
  postResponder : Nat
  capacity : Nat
  shortage : Nat
  deriving Repr

end Contract
