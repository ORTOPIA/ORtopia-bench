import Init

namespace Contract

structure Input where
  picked : Nat
  stock : Nat
  operated : Nat
  visited : Nat
  deriving Repr

end Contract
