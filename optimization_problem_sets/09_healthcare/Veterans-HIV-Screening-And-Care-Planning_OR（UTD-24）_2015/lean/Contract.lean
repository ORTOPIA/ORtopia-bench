import Init

namespace Contract

structure Input where
  returned : Nat
  waiting : Nat
  newlySampled : Nat
  deriving Repr

end Contract
