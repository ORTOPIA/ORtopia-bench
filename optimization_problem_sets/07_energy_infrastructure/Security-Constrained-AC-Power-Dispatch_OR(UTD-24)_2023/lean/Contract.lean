import Init

namespace Contract

structure Input where
  generated : Int
  demand : Int
  linePower : Int
  transformerPower : Int
  plusSlack : Int
  minusSlack : Int
  deriving Repr

end Contract
