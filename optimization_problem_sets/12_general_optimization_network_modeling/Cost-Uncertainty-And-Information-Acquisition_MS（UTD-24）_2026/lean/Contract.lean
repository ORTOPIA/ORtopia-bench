import Init

namespace Contract

structure Input where
  decision : Nat
  weightPct : Nat
  productPct : Nat
  deriving Repr

end Contract
