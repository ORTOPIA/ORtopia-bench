import CheckSubmission

namespace R20Probe
open CareSeparation
-- The standard calibration uses the mean arrival count. A support-wise
-- closure row prevents every submitted plan on this same accepted input.
theorem checked :
    (WholeReference.model par).accepts dX ∧
    (∃ x, (WholeReference.model par).feasible dX x) ∧
    ¬ (∃ x, (submitted par).feasible dX x) :=
  CareSeparation.mismatchseparation
#print axioms checked
end R20Probe
