import Init

namespace Contract

structure Input where
  startHour : Nat
  endHour : Nat
  tariffHour : Nat
  connected : Nat
  shoreHours : Nat
  deriving Repr

end Contract
