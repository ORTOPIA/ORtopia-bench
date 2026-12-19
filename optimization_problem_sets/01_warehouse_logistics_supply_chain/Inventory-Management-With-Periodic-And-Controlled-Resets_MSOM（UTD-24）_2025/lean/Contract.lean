import Init

namespace Contract

structure Input where
  stock : Int
  reset : Int
  kept : Int
  deriving Repr

end Contract
