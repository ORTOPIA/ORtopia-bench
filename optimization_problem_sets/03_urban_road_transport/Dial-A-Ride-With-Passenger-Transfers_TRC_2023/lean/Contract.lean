import Init

namespace Contract

structure Input where
  partyA : Nat
  partyB : Nat
  servedA : Nat
  servedB : Nat
  seats : Nat
  deriving Repr

end Contract
