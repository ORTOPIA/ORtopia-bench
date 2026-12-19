import Init

namespace Contract

structure Input where
  pathA : Int
  pathB : Int
  offloaded : Int
  demand : Int
  deriving Repr

end Contract
