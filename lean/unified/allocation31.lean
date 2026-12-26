
import Proof
import Mathlib.Tactic.IntervalCases
import PlanGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace IntegralAllocation
open AllocationVariants
open scoped BigOperators
open Classical
noncomputable section
def d : Input 2 where
  cost := fun prev _ => if prev = none then 1 else 0
  capacity := 1
  target := 1/2
  mass := fun k => if k = 0 then 1 else 0
  mean := 1
theorem singleSum (f : Nat → ℝ) (n : Nat) :
    (∑ k : Fin (n+1), d.mass k.val * f k.val) = f 0 := by
  simp [Fin.sum_univ_succ,d]
theorem seriesAtZero (f : Nat → ℝ) (h : 0 ≤ f 0) :
    series (fun k => d.mass k * f k) = f 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, singleSum f 0⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero => simpa using h
  | succ n => exact (singleSum f n).le
theorem accepted : accepts d := by
  have H : series d.mass = 1 := by simpa using seriesAtZero (fun _ => 1) (by norm_num)
  refine ⟨by decide,by norm_num [d],by norm_num [d],by norm_num [d],?_,?_,H,?_,?_⟩
  · intro k; simp [d]; split <;> norm_num
  · intro n; cases n with
    | zero => simp
    | succ n => simpa using (singleSum (fun _ => 1) n).le
  · intro n; cases n with
    | zero => simp [d]
    | succ n => simpa [show d.mean = 1 from rfl] using (singleSum (fun i => ((i+1:Nat):ℝ)) n).le
  · simpa [show d.mean = 1 from rfl] using seriesAtZero (fun i => ((i+1:Nat):ℝ)) (by norm_num)
theorem lastHalf : continuation .divisible d 1 (1/2) = 1/2 := by
  rw [continuation,seriesAtZero] <;> norm_num
theorem both : 1/2 ≤ continuation .divisible d 2 1 := by
  let rewards := fun k : Nat => {v : ℝ | ∃ x : ℝ, allowed .divisible 1 (k+1:Nat) x ∧
    v = min (x / (k+1:Nat)) (continuation .divisible d 1 (1-x))}
  have member : (1/2:ℝ) ∈ rewards 0 := by
    refine ⟨1/2,by norm_num [allowed],?_⟩
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,lastHalf]
    norm_num
  have bd : BddAbove (rewards 0) := by
    refine ⟨1,?_⟩
    rintro v ⟨x,hx,rfl⟩
    exact (min_le_left _ _).trans (by simpa using (hx.2.1.trans (min_le_left _ _)))
  have w := le_csSup bd member
  change 1/2 ≤ series (fun k => d.mass k * sSup (rewards k))
  rw [seriesAtZero (fun k => sSup (rewards k)) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) w)]
  exact w
def together : Plan 2 := {[0,1]}
def apart : Plan 2 := {[0],[1]}
theorem oneVehicle : (model .divisible 2).feasible d together := by
  constructor
  · intro r hr
    have hr' : r = [0,1] := Finset.mem_singleton.mp hr
    subst r
    exact ⟨by decide, by decide, both⟩
  · intro j
    fin_cases j <;> decide

theorem integerGap : continuation .wholeUnits d 2 1 = 0 := by
  let rewards := fun k : Nat => {v : ℝ | ∃ x : ℝ, allowed .wholeUnits 1 (k+1:Nat) x ∧
    v = min (x / (k+1:Nat)) (continuation .wholeUnits d 1 (1-x))}
  have last : ∀ q : ℝ, 0 ≤ q → continuation .wholeUnits d 1 q = min q 1 := by
    intro q h
    rw [continuation,seriesAtZero] <;> norm_num [h]
  have m : IsGreatest (rewards 0) 0 := by
    constructor
    · refine ⟨0,⟨le_rfl,by norm_num,⟨0,by norm_num⟩⟩,?_⟩
      rw [last _ (by norm_num)]
      norm_num
    · rintro _ ⟨x, ⟨_, h, hk⟩, rfl⟩
      obtain ⟨k,rfl⟩ := (show ∃ k : Nat, x = (k:ℝ) from hk)
      have le : k ≤ 1 := by exact_mod_cast h.trans (min_le_left _ _)
      interval_cases k <;> rw [last _ (by norm_num)] <;> norm_num
  rw [continuation]
  change series (fun k => d.mass k * sSup (rewards k)) = 0
  rw [seriesAtZero _ m.csSup_eq.ge, m.csSup_eq]

theorem underBoth :
    (∀ p : GParam, PlanGraph.Equivalent (model .divisible p) (submitted p)) ∧
    ((model .wholeUnits 2).accepts d ∧
    (∃ y, (submitted 2).feasible d y ∧ (submitted 2).observe d y = together) ∧
    ¬ ∃ x, (model .wholeUnits 2).feasible d x ∧ (model .wholeUnits 2).observe d x = together) := by
  have h := ((R13exact 2).2 d accepted together _).mp ⟨_,oneVehicle,rfl,rfl⟩
  obtain ⟨y,hy,ey,_⟩ := h
  refine ⟨R13exact, accepted, ⟨y,hy,ey⟩, ?_⟩
  rintro ⟨x,hx,he⟩
  change x = together at he
  subst x
  have g : (1/2:ℝ) ≤ continuation .wholeUnits d 2 1 :=
    (hx.1 [0,1] (Finset.mem_singleton_self _)).2.2
  rw [integerGap] at g
  norm_num at g
end
end IntegralAllocation
#print axioms IntegralAllocation.underBoth
