import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2400000
noncomputable section
open Classical WholeReference
attribute [local instance] Classical.propDecidable

abbrev p : GParam := ⟨1,1,0,1⟩
def d : Input p where
  state := fun _ => .idle
  position := fun _ => 0
  history := fun _ i => if i.val = 0 then 0 else 10
  remaining := fun _ => 0
  distance := fun _ => 1
  slow := fun _ => 1
  fast := fun _ => 1
  capacity := fun _ => 1
  cost := fun _ => 1
  origin := fun _ => 0
  destination := fun _ => 1
  size := fun _ => 1
  onboard := fun _ => none
  historicalPickup := fun _ => 0
  requested := fun _ => 10
  now := 10
  boardTime := 1
  exitTime := 1
  turnaround := 2
  maxDwell := 1
  window := 1
  bigM := 100
  waitWeight := 1
  rideWeight := 1
  tripWeight := 1

def x : Plan p where
  active := fun _ _ => true
  assign := fun _ => (0,0)
  arrive := fun _ _ i => if i.val = 0 then 10 else 12
  depart := fun _ _ i => if i.val = 0 then 11 else 13
  load := fun _ _ i => if i.val = 0 then 1 else 0
  dwell := fun _ _ _ => 1
  pickup := fun _ => 10
  dropoff := fun _ => 12
  waitBound := 0

theorem offered : (submitted p).feasible d x := by
  unfold submitted
  simp only [d,x,Bus,Stop,Trip,WholeReference.Group,p,Fin.forall_fin_succ,Fin.exists_fin_succ,
    Fin.sum_univ_one,Fin.val_succ,Fin.le_def,Fin.lt_def,Fin.ext_iff,Fin.val_last]
  norm_num [Fin.ext_iff,abs_eq_max_neg,max_def]

theorem admitted : (WholeReference.model p).accepts d := by
  exact ⟨fun _ => ⟨by norm_num [d],by norm_num [d, Fin.lt_def, p, Stop]⟩,fun _ => ⟨by norm_num [d], le_rfl⟩⟩

theorem impossible (y : Plan p) (hy : (WholeReference.model p).feasible d y) : False := by
  change WholeReference.feasible d y at hy
  have start := hy.2.2.1 0
  have used := (hy.2.1 0).2.2.1
  have pair : y.assign 0 = (0,0) := Prod.ext (Fin.eq_zero _) (Fin.eq_zero _)
  rw [pair] at used
  have active : y.active 0 0 = true := used
  have last := (hy.2.2.2.2.2.2.2.2 0 0 (Or.inl rfl)).2.2
  change max (10:ℝ) (10+2) ≤ y.arrive 0 0 0 at start
  norm_num [d,bit,active] at last
  norm_num at start
  linarith

theorem threshold31 :
    (WholeReference.model p).accepts d ∧
    (∃ a, (submitted p).feasible d a) ∧
    ¬ (∃ b, (WholeReference.model p).feasible d b) :=
  ⟨admitted, ⟨x,offered⟩,fun ⟨y,hy⟩ => impossible y hy⟩

theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  apply PlanGraph.candOnly (a := WholeReference.model p) (b := submitted p) d x admitted offered _ (h p)
  exact fun ⟨y,hy,_,_⟩ => impossible y hy
end

