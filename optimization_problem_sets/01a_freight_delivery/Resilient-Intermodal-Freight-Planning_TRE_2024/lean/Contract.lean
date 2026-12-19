import Init

namespace Contract

structure Input where
  flow : Nat
  baseCapacity : Nat
  lossPct : Nat
  prepared : Nat
  recovered : Nat
  deriving Repr

end Contract
