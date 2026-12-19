import Init

namespace Contract

structure Input where
  occupies : Int
  goesFirst : Int
  goesSecond : Int
  deriving Repr

end Contract
