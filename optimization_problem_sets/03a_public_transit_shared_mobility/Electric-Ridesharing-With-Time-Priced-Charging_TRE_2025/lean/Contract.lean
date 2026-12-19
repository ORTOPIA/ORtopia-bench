import Init

namespace Contract

structure Input where
  charge : Nat
  slope : Nat
  time : Nat
  intercept : Nat
  bigM : Nat
  active : Nat
  deriving Repr

end Contract
