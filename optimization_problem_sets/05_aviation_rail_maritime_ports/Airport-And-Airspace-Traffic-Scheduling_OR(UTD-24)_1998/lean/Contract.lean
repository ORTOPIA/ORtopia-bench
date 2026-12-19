import Init

namespace Contract

structure Input where
  upstreamNow : Int
  downstreamShifted : Int
  deriving Repr

end Contract
