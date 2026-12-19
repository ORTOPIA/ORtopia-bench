import Init

namespace Contract

structure Input where
  positive : Nat
  featureA : Nat
  featureB : Nat
  selectedA : Nat
  selectedB : Nat
  truth : Nat
  deriving Repr

end Contract
