import Init

namespace Contract

structure Input where
  arrival : Int
  dwell : Int
  departure : Int
  deriving Repr

end Contract
