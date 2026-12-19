import Init

namespace Contract

structure Input where
  elapsed : Int
  remaining : Int
  deadline : Int
  deriving Repr

end Contract

