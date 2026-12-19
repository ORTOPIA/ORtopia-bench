import Init

namespace Contract

structure Input where
  baseMWh : Nat
  bidMWh : Nat
  reserveMWh : Nat
  maximum : Nat
  onFlag : Nat
  bidPct : Nat
  reservePct : Nat
  deriving Repr

end Contract
