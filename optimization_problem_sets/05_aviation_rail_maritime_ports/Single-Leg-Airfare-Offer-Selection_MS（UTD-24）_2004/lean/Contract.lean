import Init

namespace Contract

structure Input where
  fare : Nat
  previous : Int
  lessInventory : Int
  value : Int
  deriving Repr

end Contract
