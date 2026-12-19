import Init

namespace Contract

structure Input where
  before : Int
  after : Int
  stepLength : Int
  injected : Int
  deriving Repr

end Contract
