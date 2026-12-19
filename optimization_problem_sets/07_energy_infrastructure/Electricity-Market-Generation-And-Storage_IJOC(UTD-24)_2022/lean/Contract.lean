import Init

namespace Contract

structure Input where
  prevOn : Nat
  nowOn : Nat
  startup : Nat
  deriving Repr

end Contract
