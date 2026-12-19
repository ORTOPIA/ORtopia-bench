import Init

namespace Contract

structure Input where
  residual : Int
  slackPlus : Int
  slackMinus : Int
  deriving Repr

end Contract
