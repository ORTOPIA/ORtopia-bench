import Init

namespace Contract

structure Input where
  flow : Nat
  stock : Nat
  bound : Nat
  visit : Nat
  deriving Repr

end Contract
