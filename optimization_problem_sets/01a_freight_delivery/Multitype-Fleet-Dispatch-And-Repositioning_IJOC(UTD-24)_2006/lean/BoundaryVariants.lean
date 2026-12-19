import Lean
namespace FleetArrivalBoundary

/-- The arrival date of a final-period dispatch with positive travel time is
outside the printed demand horizon. A maximum-travel-time dispatch belongs
to the next state's full rolling arrival window. -/
theorem finalDispatchHasDifferentIndexScopes
    (lastPeriod travel : Nat) (positive : 0 < travel) :
    ¬ lastPeriod + travel ≤ lastPeriod ∧
    lastPeriod + 1 ≤ lastPeriod + travel ∧
    lastPeriod + travel < (lastPeriod + 1) + travel := by omega

end FleetArrivalBoundary
