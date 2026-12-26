import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open MeasureTheory
theorem sameCashFlow {p : Parameter} (d : Input p) (x : Feedback) (w : WholeReference.Path) :
    ledger d x w = profit d x w := rfl
theorem sameExpectedRevenue {p : Parameter} (d : Input p) (x : Feedback) :
    (submitted p).value d x = (model p).value d x := by
  change ((∫⁻ w, ENNReal.ofReal (ledger d x w) ∂d.law) : EReal) -
    ((∫⁻ w, ENNReal.ofReal (-ledger d x w) ∂d.law) : EReal) = _
  simp_rw [sameCashFlow]
  rfl
#print axioms sameExpectedRevenue
end
