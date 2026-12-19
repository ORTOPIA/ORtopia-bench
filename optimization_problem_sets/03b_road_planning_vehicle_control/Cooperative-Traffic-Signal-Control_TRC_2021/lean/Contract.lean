import Init

namespace Contract

structure Input where
  queued : Int
  moving : Int
  occupancy : Int
  capacity : Int
  deriving Repr

end Contract
