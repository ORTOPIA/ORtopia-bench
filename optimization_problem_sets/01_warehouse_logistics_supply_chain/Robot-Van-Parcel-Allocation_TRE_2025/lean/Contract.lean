import Init

namespace Contract

structure Input where
  weight : Nat
  limitWeight : Nat
  size : Nat
  limitSize : Nat
  van : Nat
  robot : Nat
  deriving Repr

end Contract
