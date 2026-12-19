import Init

namespace Contract

structure Input where
  remaining : Nat
  requirementA : Nat
  requirementB : Nat
  acceptA : Nat
  acceptB : Nat
  deriving Repr

end Contract
