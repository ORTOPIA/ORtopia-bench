import Init

namespace Contract

structure Input where
  assignedCost : Nat
  pathCost : Nat
  bigM : Nat
  pathFeasible : Nat
  deriving Repr

end Contract
