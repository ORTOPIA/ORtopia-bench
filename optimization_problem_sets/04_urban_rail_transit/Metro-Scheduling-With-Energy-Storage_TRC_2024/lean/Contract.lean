import Init

namespace Contract

structure Input where
  onboard : Nat
  alighting : Nat
  waiting : Nat
  boarding : Nat
  deriving Repr

end Contract
