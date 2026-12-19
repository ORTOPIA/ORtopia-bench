import Init

namespace Contract

structure Input where
  initial : Int
  purchases : Int
  remaining : Int
  deriving Repr

end Contract
