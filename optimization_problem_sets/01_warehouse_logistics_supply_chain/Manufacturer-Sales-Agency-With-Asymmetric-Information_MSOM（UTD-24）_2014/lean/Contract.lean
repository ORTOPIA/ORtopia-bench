import Init

namespace Contract

structure Input where
  order : Int
  commission : Int
  salary : Int
  payment : Int
  deriving Repr

end Contract
