import Init

namespace Contract

structure Input where
  upstream : Int
  downstream : Int
  resistance : Int
  reactance : Int
  activePower : Int
  reactivePower : Int
  deriving Repr

end Contract
