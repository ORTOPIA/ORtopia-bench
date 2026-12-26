import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace RailP0123
set_option maxHeartbeats 1800000
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

namespace IndexGap
open ModelJudge
variable {I P V : Type} {a b : Model I P V}

theorem costGap (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (apart : ∀ y : b.Raw d, b.feasible d y → b.value d y ≠ a.value d x) :
    ¬ PlanGraph.Equivalent a b := by
  apply PlanGraph.refOnly d x hd hx
  rintro ⟨y,hy,_,hv⟩
  exact apart y hy hv

theorem publicGap (d : I) (x : a.Raw d) (hd : a.accepts d) (hx : a.feasible d x)
    (apart : ∀ y : b.Raw d, b.feasible d y → b.observe d y = a.observe d x →
       b.value d y ≠ a.value d x) :
    ¬ PlanGraph.Equivalent a b := by
  apply PlanGraph.refOnly d x hd hx
  rintro ⟨y,hy,ho,hv⟩
  exact apart y hy ho hv
end IndexGap


open WholeReference
abbrev p : GParam := ⟨2,1,8,1,fun _ => 0,0⟩
def saving (i : Train p) (_ : Station p) : ℝ := if i.val = 0 then 1 else 3
def d : GInput p where
  probability := fun _ => 1
  origin := fun _ _ => 0
  destination := fun _ _ => 2
  arrives := fun _ _ => 1
  riders := fun _ _ => 1
  baseline := fun i => if i.val = 0 then 1 else 6
  adjustmentLow := fun _ => 0
  adjustmentHigh := fun _ => 0
  dwellLow := fun _ _ => 0
  dwellHigh := fun _ _ => 1
  travel := fun _ _ => 2
  acceleration := fun _ _ => 0
  deceleration := saving
  headway := 1
  directArc := fun _ _ _ => false
  directTime := fun _ _ _ => 1
  capacity := 1
  inventory := fun _ => 1
  inventoryLimit := fun _ => 2
  scheduledCost := fun _ _ => 1
  directCost := fun _ _ _ => 1
  passengerWeight := 1
  operatingWeight := 1
  timeValue := 1
  waitingWeight := 1
  ridingWeight := 1
def whenAt (i : Train p) (u : Station p) : Minute p :=
  if i.val = 0 then (if u.val = 0 then ⟨0,by decide⟩ else if u.val = 1 then ⟨1,by decide⟩ else ⟨3,by decide⟩)
  else (if u.val = 0 then ⟨5,by decide⟩ else if u.val = 1 then ⟨4,by decide⟩ else ⟨6,by decide⟩)
def x : GPlan p where
  shared := ⟨fun _ u => decide (u.val ≠ 1),whenAt,whenAt⟩
  response := fun _ => ⟨fun _ _ => 0,fun _ _ _ => none,fun _ => .inl 0⟩

theorem indexAdmitted : (gold p).accepts d := by
  simp only [gold, WholeReference.model, d, Scenario, WholeReference.Group, p, Fin.sum_univ_one]
  <;> norm_num
theorem noChange (w : Scenario p) (u v : Station p) (t : Minute p) :
    stock d x w u v t = 1 := by
  simp [stock, x, d, directModules, modules]
theorem indexFeasible : (gold p).feasible d x := by
  constructor
  · simp only [timetableOk, d, x, clock, saving, bit, Train, Station, p,
      Fin.forall_fin_succ, Fin.val_succ, Fin.val_last]
    <;> norm_num [whenAt, Fin.val_succ]
  · intro w
    simp only [responseOk, noChange]
    simp [d, x, WholeReference.Group, p, directModules]


-- Unequal braking savings are part of the public data. Verify the
-- train-specific running-time identity for every submitted feasible plan.
theorem indexed (q : GParam) (a : GInput q) (y : (submitted q).Raw a)
    (hf : (submitted q).feasible a y) (i : Train q) (u v : Station q)
    (next : u.val+1=v.val) :
    let z := ((submitted q).observe a y).shared
    (clock (z.arrival i v) : ℝ) = clock (z.departure i u) + a.travel u (z.departure i u) -
      a.acceleration i u * (1-bit (z.stops i u)) - a.deceleration i v * (1-bit (z.stops i v)) := by
  have h := (hf.2.2.2.1 i u v next.symm).2
  dsimp only [submitted,clock,bit]
  push_cast
  linarith only [h]

-- The admitted reference has no lower bound on net segment time. Here
-- train 2 must skip the middle station to fit its horizon. The resulting
-- segment has duration -1, which this submission explicitly excludes.
theorem impossible (y : (submitted p).Raw d) (hf : (submitted p).feasible d y) : False := by
  have base := ((hf.1 1 0).2 rfl).1
  have start := (hf.2.1 1 0).2
  have middle := (hf.2.1 1 1).2
  have lastStop := (hf.1 1 2).1 (Or.inr rfl)
  have fst := hf.2.2.2.1 1 0 1 rfl
  have snd := (hf.2.2.2.1 1 1 2 rfl).2
  have cap : ((y.1.shared.arrival 1 2).val : ℝ) < 8 := by
    exact_mod_cast (show (y.1.shared.arrival 1 2).val < 8 from (y.1.shared.arrival 1 2).isLt)
  have nonneg := fst.1
  have timing := fst.2
  cases h : y.1.shared.stops 1 1 <;>
    norm_num [d,saving,p,lastStop,h] at base timing snd <;>
    linarith only [base,start,middle,nonneg,timing,snd,cap]

theorem separation : ¬ ∀ q : GParam, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  intro h
  apply PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible _ (h p)
  rintro ⟨y,hy,_,_⟩
  exact impossible y hy
end RailP0123
end
