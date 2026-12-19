import Init

namespace Contract

structure Input where
  online : Nat
  p : Int
  q : Int
  pMin : Int
  pMax : Int
  qMin : Int
  qMax : Int
  deriving Repr

end Contract
