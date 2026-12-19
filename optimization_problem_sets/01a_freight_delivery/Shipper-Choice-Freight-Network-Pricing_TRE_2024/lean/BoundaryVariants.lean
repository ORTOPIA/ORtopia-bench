import Lean
namespace CargoRevenueBoundary

/-- Both services cover the same OD. One unit of demand is assigned to the
first, while the second also operates. The printed same-service term and
the total-frequency product in the utility give distinct numerical values. -/
theorem aggregateFrequencyAddsCrossServiceTerms :
    (1:Nat)*1 + 1*0 = 1 ∧ ((1:Nat)+1)*(1+0) = 2 ∧
    (1:Nat)*1+1*0 ≠ (1+1)*(1+0) := by decide

end CargoRevenueBoundary
