-- The public reset recurrence now includes a unit fast-scenario offset.
-- Derive this from the current recurrence before factoring scenario charges.
open RenewalMaintenance in
theorem generalReset (d : WholeReference.Input p) (x : Severity p) (h : Strategic p)
    (c : C p) (m : Bool) (n : Nat) (hn : (h c).map Fin.val = some n) :
    RenewalMaintenance.cond d x h c m (n+1) =
      d.renewed c + (if m then 1 else 0) := by
  simp [RenewalMaintenance.cond,hn]

open RenewalMaintenance in
theorem fastOffset (d : WholeReference.Input p) (x : Severity p) (h : Strategic p)
    (c : C p) (hn : (h c).map Fin.val = some 0) :
    RenewalMaintenance.cond d x h c true 1 = RenewalMaintenance.cond d x h c false 1 + 1 := by
  rw [generalReset d x h c true 0 hn,generalReset d x h c false 0 hn]
  simp

open RenewalMaintenance in
def separateCost (d : WholeReference.Input p) (x : Severity p) (h : Strategic p) :=
  ∑ c, (d.slow * (∑ t : Fin p.prediction, |RenewalMaintenance.cond d x h c false (t.val+1)-d.reference c|) +
    d.fast * (∑ t : Fin p.prediction, |RenewalMaintenance.cond d x h c true (t.val+1)-d.reference c|) +
    if (h c).isSome then d.costScale*d.renewalCost c else 0)

open RenewalMaintenance in
theorem scenarioCosts (d : WholeReference.Input p) (x : Severity p) (h : Strategic p) :
    highCost d x h = separateCost d x h := by
  simp only [highCost,separateCost,Finset.mul_sum,Finset.sum_add_distrib]

open RenewalMaintenance in
def table (d : WholeReference.Input p) (w : Severity p)
    (xs : WholeReference.Plan p) : WholeReference.Value p :=
  (xs.foldr (fun a (tail : Severity p → WholeReference.Value p) state =>
    let us := eligibleSet d a.high
    let entries := a.trials.map fun t => (midCost d t.slots, ((List.finRange (p.extraSlots+1)).filter
      (fun s => decide ((t.slots s).hi ≤ lineEnd d))).map fun s => lowValue d state (remaining d us t s.val) (t.clusters s))
    (separateCost d state a.high,entries)::tail (nextSeverity d state a)) (fun _ => [])) w

theorem tableEq (d : Input p) (x : Plan p) (w : RenewalMaintenance.Severity p) :
    RenewalMaintenance.values d w x = table d w x := by
  induction x generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [RenewalMaintenance.values,table,List.foldr_cons,scenarioCosts]
    exact congrArg (List.cons _) (ih _)
def score (d : Input p) (x : Plan p) := table d d.initial x
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := tableEq d x d.initial
def rows (d : Input p) (x : Plan p) := RenewalMaintenance.execute d p.days d.initial x
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x := Iff.rfl
