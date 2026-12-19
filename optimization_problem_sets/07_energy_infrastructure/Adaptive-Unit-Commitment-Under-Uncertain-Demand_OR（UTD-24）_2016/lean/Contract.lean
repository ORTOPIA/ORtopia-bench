import Init

namespace Contract

structure Input where
  current : Int
  prior : Int
  startup : Int
  shutdown : Int
  deriving Repr

end Contract
