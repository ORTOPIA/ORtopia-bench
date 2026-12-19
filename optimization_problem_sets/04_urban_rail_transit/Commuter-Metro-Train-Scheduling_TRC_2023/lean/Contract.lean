import Init

namespace Contract

structure Input where
  timeI : Int
  timeJ : Int
  runI : Int
  runJ : Int
  margin : Int
  bigM : Int
  orderIJ : Int
  deriving Repr

end Contract
