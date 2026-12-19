import Init

namespace Contract

structure Input where
  weightA : Int
  weightB : Int
  bufferA : Int
  bufferB : Int
  boundary : Int
  deriving Repr

end Contract
