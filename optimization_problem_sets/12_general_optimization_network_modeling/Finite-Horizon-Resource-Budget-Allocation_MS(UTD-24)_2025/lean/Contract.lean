import Init

namespace Contract

structure Input where
  useFirst : Nat
  useSecond : Nat
  useThird : Nat
  budget : Nat
  deriving Repr

end Contract
