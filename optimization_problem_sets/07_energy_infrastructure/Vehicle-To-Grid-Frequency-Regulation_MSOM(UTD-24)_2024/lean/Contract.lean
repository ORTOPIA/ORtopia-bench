import Init

namespace Contract

structure Input where
  reserve : Int
  baseline : Int
  chargeLimit : Int
  dischargeLimit : Int
  deriving Repr

end Contract
