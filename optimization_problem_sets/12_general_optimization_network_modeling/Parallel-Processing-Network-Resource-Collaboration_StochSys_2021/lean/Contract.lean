import Init

namespace Contract

structure Input where
  idle : Int
  clock : Int
  busy : Int
  deriving Repr

end Contract

