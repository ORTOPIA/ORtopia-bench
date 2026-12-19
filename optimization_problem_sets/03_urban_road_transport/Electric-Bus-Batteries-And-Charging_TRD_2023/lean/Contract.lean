import Init

namespace Contract

structure Input where
  arrive : Nat
  departPrev : Nat
  robustUse : Nat
  deriving Repr

end Contract
