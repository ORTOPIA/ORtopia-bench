import Init

namespace Contract

structure Input where
  departure : Nat
  service : Nat
  travel : Nat
  arrival : Nat
  bigM : Nat
  used : Nat
  deriving Repr

end Contract
