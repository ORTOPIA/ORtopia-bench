import Init

namespace Contract

structure Input where
  load : Int
  capacity : Int
  bigM : Int
  selected : Int
  deriving Repr

end Contract
