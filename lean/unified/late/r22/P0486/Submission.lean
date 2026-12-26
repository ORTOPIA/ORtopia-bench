import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
open MeasureTheory
open scoped ENNReal
def ledger {p : Parameter} (d : Input p) (x : Feedback) (w : WholeReference.Path) : ℝ :=
  let rows := history d x w
  let payments := (rows.filter (fun r => r.2.2)).map (fun r => (r.1,r.2.1))
  revenueThrough payments d.horizon -
    ∑ i, (d.salesPenalty i * max (target (d.salesTarget i) - salesThrough payments (d.deadline i)) 0 +
      d.cashPenalty i * max (target (d.cashTarget i) - revenueThrough payments (d.deadline i)) 0)
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) EReal where
  Raw := fun _ => Feedback
  accepts := legal
  feasible := admissible
  observe := fun _ x => x.post
  value := fun d x =>
    ((∫⁻ w, ENNReal.ofReal (ledger d x w) ∂d.law) : EReal) -
    ((∫⁻ w, ENNReal.ofReal (-ledger d x w) ∂d.law) : EReal)
  sense := .max
end
