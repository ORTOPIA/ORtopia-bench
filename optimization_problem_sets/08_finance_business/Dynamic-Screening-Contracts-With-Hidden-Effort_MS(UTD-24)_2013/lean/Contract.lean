import Init

namespace Contract

structure Input where
  bad : Int
  good : Int
  badOther : Int
  goodOther : Int
  reserve : Int
  deriving Repr

end Contract
