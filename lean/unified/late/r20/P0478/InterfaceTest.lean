import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open RenewalMaintenance
theorem resetLaw {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p) (h : Strategic p)
    (c : C p) (m : Bool) (hn : (h c).map Fin.val = some 0) :
    RenewalMaintenance.cond d x h c m 1 = d.renewal c m := by simp [RenewalMaintenance.cond, hn]
theorem noFastOffset {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p) (h : Strategic p)
    (c : C p) (hn : (h c).map Fin.val = some 0) (same : d.renewal c true = d.renewal c false) :
    RenewalMaintenance.cond d x h c true 1 = RenewalMaintenance.cond d x h c false 1 :=
  (resetLaw d x h c true hn).trans (same.trans (resetLaw d x h c false hn).symm)
#print axioms noFastOffset
end
