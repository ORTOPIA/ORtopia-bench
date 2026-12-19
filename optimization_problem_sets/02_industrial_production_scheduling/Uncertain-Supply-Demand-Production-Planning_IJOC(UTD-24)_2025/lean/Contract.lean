import Init

namespace Contract

structure Input where
  fullPrice : Int
  discount : Int
  inventory : Int
  deriving Repr

end Contract
