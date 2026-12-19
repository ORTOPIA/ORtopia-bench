import Init

namespace Contract

structure Input where
  time : Nat
  serviceRate : Nat
  slack : Nat
  completedA : Nat
  completedB : Nat
  deriving Repr

end Contract
