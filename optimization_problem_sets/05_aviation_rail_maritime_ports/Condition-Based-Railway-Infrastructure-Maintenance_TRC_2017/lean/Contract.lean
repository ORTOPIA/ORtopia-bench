import Init

namespace Contract

structure Input where
  successes : Int
  scenarios : Int
  thresholdNum : Int
  thresholdDen : Int
  deriving Repr

end Contract
