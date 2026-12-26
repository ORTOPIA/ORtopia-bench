import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
open Classical
def fromLast {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) (t : Clock p) :=
  let g := previous x i t.val
  let r := (x.chosen i).filter fun u => u.val = g
  let space := if r.Nonempty then (∑ u ∈ r, level x i u)
               else if d.observed i ≤ 0 then d.size i else d.observed i
  if t.val = 0 then (if d.observed i ≤ 0 then 1 else 0)
  else risk d x i g g space (t.val - g)
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => planned d x + failure d x +
    ∑ i ∈ d.bins, ∑ t : Clock p,
      (d.overflowFee i + (if ∃ u ∈ x.chosen i, u.val = t.val then 0 else d.emergency i)) * fromLast d x i t
  sense := .min
end
