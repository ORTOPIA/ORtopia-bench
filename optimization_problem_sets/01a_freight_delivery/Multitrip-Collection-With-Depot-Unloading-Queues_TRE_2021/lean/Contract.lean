import Init

namespace Contract

structure Input where
  quantityA : Nat
  quantityB : Nat
  timePerUnit : Nat
  slotStart : Nat
  slotEnd : Nat
  deriving Repr

end Contract
