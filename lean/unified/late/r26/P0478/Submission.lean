import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
namespace Benchmark
open RenewalMaintenance
def state {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p)
    (h : Strategic p) (c : C p) (m : Bool) : Nat → ℝ
  | 0 => avg d x c
  | n+1 => if (h c).map Fin.val = some n then d.renewal c m
           else d.deterioration c m (state d x h c m n)
def table {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p) (h : Strategic p) :=
  ∑ c, (d.slow c * (∑ t : Fin p.prediction, |state d x h c false (t.val+1)-d.reference c|) +
    d.fast c * (∑ t : Fin p.prediction, |state d x h c true (t.val+1)-d.reference c|) +
    if (h c).isSome then d.costScale*d.renewalCost c else 0)
open Classical
def safe {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p)
    (h : Strategic p) (c : C p) (m : Bool) :=
  ∀ t : Fin p.prediction, state d x h c m (t.val+1) ≤ d.limit c
def feasibleDay {p : WholeReference.Parameter} (d : WholeReference.Input p) (x : Severity p)
    (h : Strategic p) :=
  (∀ t : Fin p.control, (Finset.univ.filter fun c => h c=some t).card ≤ d.crew) ∧
  d.eta ≤ ∏ c, ((if safe d x h c false then d.slow c else 0)+(if safe d x h c true then d.fast c else 0))
def run {p : WholeReference.Parameter} (d : WholeReference.Input p) :
    Nat → Severity p → WholeReference.Plan p → Prop
  | 0,_,ls => ls=[]
  | _+1,_,[] => False
  | n+1,w,a::as =>
    let us := eligibleSet d a.high
    feasibleDay d w a.high ∧ (∀ h, feasibleDay d w h → table d w a.high ≤ table d w h) ∧
    (if us=∅ then a.trials=[] ∧ a.treated=∅ else
      (0 < ∑ u ∈ us, w u) ∧ iterate d w us (estimate d us) a.trials a.treated) ∧
    run d n (nextSeverity d w a) as
def scores {p : WholeReference.Parameter} (d : WholeReference.Input p) :
    Severity p → WholeReference.Plan p → WholeReference.Value p
  | _,[] => []
  | w,a::as =>
    let us := eligibleSet d a.high
    let entries := a.trials.map fun t => (midCost d t.slots, (enabled d t).map fun s => lowValue d w (unserved d us t s) (t.clusters s))
    (table d w a.high,entries)::scores d (nextSeverity d w a) as
end Benchmark
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => p.control ≤ p.prediction ∧ (∀ c, 0 ≤ d.slow c ∧ 0 ≤ d.fast c ∧ d.slow c+d.fast c=1) ∧
    (∀ c, ∃ u, d.component u=c) ∧ (∀ u, d.trackMin ≤ d.position u ∧ d.position u ≤ d.trackMax) ∧
    p.extraTariffs ≤ p.extraSlots ∧ ∀ j : RenewalMaintenance.Tariff p, d.boundary j.castSucc<d.boundary j.succ
  feasible := fun d => Benchmark.run d p.days d.initial
  observe := fun _ a => a
  value := fun d => Benchmark.scores d d.initial
  sense := .min
end

namespace General
open RenewalMaintenance Classical
open scoped BigOperators
noncomputable section
variable {q : Spec}
def penalties (d : Data q) (s : Strategy q) :=
  ∑ c, ∑ n : Fin q.grid.prediction, match active d s c n.val with
    | none => 0
    | some a => d.scale * d.penalty c a
def scenarioCost (d : Data q) (w : Severity q.grid) (s : Strategy q) (h : Scene q) :=
  (∑ c, ∑ n : Fin q.grid.prediction, |(path d w s h (n.val+1) c).1 - d.reference c|) +
    penalties d s
def criterion (d : Data q) (w : Severity q.grid) (s : Strategy q) :=
  ∑ h, d.probability h * scenarioCost d w s h
def feasibleStage (d : Data q) (w : Severity q.grid) (s : Strategy q) :=
  times d s ∧ (∑ h, d.probability h * if allowed d w s h then 1 else 0) ≥ d.eta
def checkDays (d : Data q) : Nat → Severity q.grid → List (Stage q) → Prop
  | 0,_,ls => ls = []
  | _+1,_,[] => False
  | n+1,w,x::xs =>
    feasibleStage d w x.schedule ∧
    (∀ s, feasibleStage d w s → criterion d w x.schedule ≤ criterion d w s) ∧
    applyDay d w x ∧
    (∀ a, let jobs := pending d x.schedule a
          let us := d.eligible a w jobs
          ∀ t ∈ x.trials a, remaining (d.work a) us t (q.grid.extraSlots+1) ≠ ∅ →
            0 < ∑ u ∈ us, w u) ∧
    checkDays d n (next d w x (q.grid.days-(n+1))) xs
def results (d : Data q) : Nat → Severity q.grid → List (Stage q) → List (Outcome q)
  | _,_,[] => []
  | n,w,x::xs => (criterion d w x.schedule, prices d w x)::results d (n+1) (next d w x n) xs
def submitted (q : Spec) : ModelJudge.Model (Data q) (List (Stage q)) (List (Outcome q)) where
  Raw := fun _ => List (Stage q)
  accepts := legalData
  feasible := fun d => checkDays d q.grid.days d.initial
  observe := fun _ x => x
  value := fun d => results d 0 d.initial
  sense := .min
end
end General
