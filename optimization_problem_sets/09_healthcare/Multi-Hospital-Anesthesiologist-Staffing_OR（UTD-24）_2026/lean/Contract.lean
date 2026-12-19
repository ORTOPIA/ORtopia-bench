import Init

namespace Contract

structure Input where
  onCall : Nat
  siteA : Nat
  siteB : Nat
  deriving Repr

end Contract
