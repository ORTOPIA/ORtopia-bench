import Init

namespace Contract

structure Input where
  assigned : Int
  regular : Int
  calledIn : Int
  deriving Repr

end Contract
