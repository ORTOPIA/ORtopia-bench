import Init

namespace Contract

structure Input where
  attract : Nat
  decline : Nat
  listed : Nat
  orderPct : Nat
  deriving Repr

end Contract
