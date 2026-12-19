import Init

namespace Contract

structure Input where
  initial : Nat
  arrivals : Nat
  abandonments : Nat
  completedMatches : Nat
  remaining : Nat
  deriving Repr

end Contract
