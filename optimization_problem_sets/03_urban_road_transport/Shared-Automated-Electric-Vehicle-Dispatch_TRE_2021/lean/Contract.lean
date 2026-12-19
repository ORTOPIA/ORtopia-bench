import Init

namespace Contract

structure Input where
  age : Nat
  nextAge : Nat
  assigned : Nat
  interarrival : Nat
  deriving Repr

end Contract
