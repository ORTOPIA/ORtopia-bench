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
namespace RailP0270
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
abbrev p : GParam := ⟨2,0,0,1⟩
def v (b : Bus p) : ℝ := if b.val = 0 then 1 else 2
def d : GInput p where
  state := fun _ => .idle
  position := fun _ => 0
  history := fun _ _ => 0
  remaining := fun _ => 0
  distance := fun _ => 2
  slow := v
  fast := v
  capacity := fun _ => 1
  cost := fun _ => 1
  origin := fun _ => 0
  destination := fun _ => 1
  size := fun _ => 1
  onboard := fun _ => none
  historicalPickup := fun _ => 0
  requested := fun _ => 0
  now := 0
  boardTime := 0
  exitTime := 0
  turnaround := 0
  maxDwell := 1
  window := 2
  bigM := 100
  waitWeight := 1
  rideWeight := 1
  tripWeight := 1

def atStop (b : Bus p) (_ : Trip p) (s : Stop p) : ℝ :=
  if s.val = 0 then 0 else if b.val = 0 then 2 else 1
def x : GPlan p where
  active := fun _ _ => false
  assign := fun _ => (1,0)
  arrive := atStop
  depart := atStop
  load := fun _ _ _ => 0
  dwell := fun _ _ _ => 0
  pickup := fun _ => 0
  dropoff := fun _ => 1
  waitBound := -1


theorem indexAdmitted : (gold p).accepts d := by
  simp only [gold, WholeReference.model, d, v, Bus, Stop, WholeReference.Group, p, Fin.forall_fin_succ,
    Fin.val_succ, Fin.lt_def]
  <;> norm_num

-- Check both indexed speed bounds on all remaining segments, even for
-- inactive trips. Each bus has its own speed interval.
theorem indexed (q : GParam) (a : GInput q) (y : (submitted q).Raw a)
    (hf : (submitted q).feasible a y) (b : Bus q) (k : Trip q) (i j : Stop q)
    (next : i.val+1 = j.val) (first : firstStop a b k ≤ i) :
    let z := (submitted q).observe a y
    a.distance i / a.fast b ≤ z.arrive b k j - z.depart b k i ∧
    z.arrive b k j - z.depart b k i ≤ a.distance i / a.slow b := by
  apply hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b k i j
  refine ⟨?_,next.symm⟩
  by_cases hk : k = 0
  · subst k
    by_cases hs : a.state b = .idle
    · simp [hs]
    · unfold firstStop at first
      rw [if_pos ⟨rfl,hs⟩] at first
      rw [if_neg (fun h => h.elim hs (fun hz => hz rfl))]
      exact first
  · have different : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [different]

-- With no groups, a bound checked only inside ∀ g is unconstrained.
-- The two unequal speeds still force different timings here.
theorem offered : (submitted p).feasible d x := by
  simp only [submitted, d,x,atStop,v, Bus,Stop,Trip,WholeReference.Group,p,
    Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_one,Fin.sum_univ_two, Fin.val_succ,
    Fin.le_def,Fin.lt_def,Fin.ext_iff,Fin.val_last]
  <;> norm_num [Fin.ext_iff,abs_eq_max_neg,max_def]

theorem separation : ¬ ∀ q : GParam, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  intro h
  apply PlanGraph.candOnly (a:=gold p) (b:=submitted p) d x indexAdmitted offered _ (h p)
  rintro ⟨y,hy,hs,_⟩
  change y = x at hs
  subst y
  have hw : 0 ≤ x.waitBound := hy.1
  norm_num [x] at hw
end RailP0270
end
