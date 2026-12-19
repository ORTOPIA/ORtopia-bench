import Mathlib.Data.Real.Basic

namespace AdaptedBookingBoundary

/-- For an atom at zero, conditioning on a positive fare removes that atom.
The printed ratio has a strictly larger numerator and the same positive denominator. -/
theorem conditionalCdfDisagreesAtZeroAtom (cdfAtZero cdfAtFare : ℝ)
    (atom : 0 < cdfAtZero) (positiveChance : cdfAtZero < 1) :
    (cdfAtFare - cdfAtZero) / (1 - cdfAtZero) < cdfAtFare / (1 - cdfAtZero) := by
  exact (div_lt_div_right (sub_pos.mpr positiveChance)).mpr (sub_lt_self _ atom)

end AdaptedBookingBoundary
