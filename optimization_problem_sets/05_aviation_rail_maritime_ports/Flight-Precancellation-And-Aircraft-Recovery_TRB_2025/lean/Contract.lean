import Init

namespace Contract

structure Input where
  routeCount : Nat
  preCancel : Nat
  recourseCancel : Nat
  deriving Repr

end Contract
