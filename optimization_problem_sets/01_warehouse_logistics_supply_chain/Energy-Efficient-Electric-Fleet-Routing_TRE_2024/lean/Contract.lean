import Init

namespace Contract

structure Input where
  active : Int
  originCharge : Int
  consumed : Int
  added : Int
  destCharge : Int
  deriving Repr

end Contract
