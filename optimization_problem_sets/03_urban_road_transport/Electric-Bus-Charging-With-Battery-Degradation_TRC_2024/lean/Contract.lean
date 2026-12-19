import Init

namespace Contract

structure Input where
  sucEnergy : Int
  prevEnergy : Int
  rate : Int
  duration : Int
  active : Int
  consumption : Int
  bigM : Int
  deriving Repr

end Contract
