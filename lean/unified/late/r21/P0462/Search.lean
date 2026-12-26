import Submission
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AllocationWitness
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
  states := fun _ _ => {0,1}
  offers := fun _ _ q _ => if q = 1 then {0,1} else {0}
theorem singleSum (f : Nat → ℝ) (n : Nat) :
    (∑ k : Fin (n+1), d.mass k.val * f k.val) = f 0 := by
  simp [Fin.sum_univ_succ,d]
theorem sumAtZero (f : Nat → ℝ) :
    (∑' k : Nat, d.mass k * f k) = f 0 := by
  rw [tsum_eq_single 0 (by intro k hk; simp [d,hk])]
  simp [d]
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
theorem allowedData : (submitted 2).accepts d := by
  refine ⟨accepted,⟨{0},fun _ => 1,by simp,by simp,by intro i; simp [d]⟩,?_⟩
  intro r hr hn
  refine ⟨by simp [d],?_⟩
  intro i hi he q hq k hk
  have ek : k = 0 := by by_contra a; simp [d,a] at hk
  subst k
  simp only [d,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl|rfl <;> norm_num [boundsOK,d,Set.Nonempty]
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
theorem oneVehicle : (WholeReference.model 2).feasible d together := by
  constructor
  · intro r hr
    have hr' : r = [0,1] := Finset.mem_singleton.mp hr
    subst r
    exact ⟨by decide, by decide, both⟩
  · intro j
    fin_cases j <;> decide
def witness : Evaluation 2 where
  selected := apart
  v := fun r i q => if i=r.length then q else 0
  H := fun _ _ _ _ => 0
theorem twoVehicles : (submitted 2).feasible d witness := by
  refine ⟨?_,?_,?_⟩
  · intro r hr hn
    constructor
    · intro q hq
      rw [sumAtZero]
      simp [d] at hq
      rcases hq with rfl|rfl <;> norm_num [witness]
    intro i hi he q hq
    refine ⟨?_,by simpa [witness] using (summable_zero : Summable (fun _ : Nat => (0:ℝ))),?_⟩
    · intro k hk
      have e : k = 0 := by by_contra a; simp [d,a] at hk
      subst k
      simp [d] at hq
      rcases hq with rfl|rfl <;> by_cases e : i+1 = r.length <;>
        norm_num [witness,d,e,IsGreatest,upperBounds]
    · simp [witness,ne_of_lt he]
  · intro r hr
    simp [witness,apart] at hr
    rcases hr with rfl|rfl <;> norm_num [d,witness]
  · intro j
    change (apart.filter (fun r => j ∈ r)).card = 1
    fin_cases j <;> decide
theorem needTwo (x : Evaluation 2) (h : (submitted 2).feasible d x) :
    2 ≤ x.selected.card := by
  have short (r : Route 2) (hr : r ∈ x.selected) : r.length = 1 := by
    obtain ⟨ne,nd,qual⟩ := h.2.1 r hr
    have pos : 0 < r.length := List.length_pos.mpr ne
    by_contra bad
    have long : 1 < r.length := by omega
    obtain ⟨last,recurs⟩ := h.1 r ne nd
    have capZero : x.v r 2 0 ≤ 0 := by
      by_cases e : 2 = r.length
      · have idx : x.v r 2 0 = x.v r r.length 0 := congrArg (fun n : Nat => x.v r n 0) e
        rw [idx,last 0 (by simp [d]),sumAtZero]
        norm_num
      · obtain ⟨hmax,_,v⟩ := recurs 2 (by decide) (by omega) 0 (by simp [d])
        rw [v,sumAtZero]
        obtain ⟨a,ha,eq⟩ := (hmax 0 (by norm_num [d])).1
        simp [d] at ha
        subst a
        rw [←eq]
        exact (min_le_left _ _).trans (by norm_num)
    obtain ⟨hmax,_,v⟩ := recurs 1 (by decide) long 1 (by simp [d])
    change (1/2:ℝ) ≤ x.v r 1 1 at qual
    rw [v,sumAtZero] at qual
    obtain ⟨a,ha,eq⟩ := (hmax 0 (by norm_num [d])).1
    rw [←eq] at qual
    simp [d] at ha
    rcases ha with rfl|rfl
    · have h := qual.trans (min_le_left _ _)
      norm_num at h
    · have h := qual.trans (min_le_right _ _)
      norm_num at h
      linarith
  have cover (j : Customer 2) : [j] ∈ x.selected := by
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (h.2.2 j)
    have mem := Finset.mem_filter.mp (show r ∈ x.selected.filter (fun r => j ∈ r) by rw [hr];simp)
    obtain ⟨i,ei⟩ := List.length_eq_one.mp (short r mem.1)
    rw [ei] at mem
    simp at mem
    exact mem.2.symm ▸ mem.1
  have sub : apart ⊆ x.selected := by
    intro r hmem
    simp [apart] at hmem
    rcases hmem with rfl|rfl <;> apply cover
  exact le_trans (by decide : 2 ≤ apart.card) (Finset.card_le_card sub)
theorem cost (x : Plan 2) : (∑ r in x, travel d none r) = (x.card:ℝ) := by
  have noCost (j : Customer 2) (r : Route 2) : travel d (some j) r = 0 := by
    induction r generalizing j with
    | nil => simp [travel,d]
    | cons i r ih => rw [travel, ih]; simp [d]
  have unit (r : Route 2) : travel d none r = 1 := by
    cases r with
    | nil => simp [travel,d]
    | cons i r => rw [travel,noCost];simp [d]
  simp [unit]
theorem optimalGap :
    (WholeReference.model 2).accepts d ∧ (submitted 2).accepts d ∧
    IsLeast {v | ∃ x, (WholeReference.model 2).feasible d x ∧ (WholeReference.model 2).value d x = v} 1 ∧
    IsLeast {v | ∃ x, (submitted 2).feasible d x ∧ (submitted 2).value d x = v} 2 := by
  refine ⟨accepted,allowedData,⟨⟨together,oneVehicle,?_⟩,?_⟩,⟨⟨witness,twoVehicles,?_⟩,?_⟩⟩
  · exact (cost together).trans (by simp [together])
  · rintro v ⟨x,hx,rfl⟩
    have hc : 0 < x.card := by
      have hh := hx.2 0
      exact lt_of_lt_of_le (by rw [hh];decide) (Finset.card_filter_le x (fun r => (0 : Customer 2) ∈ r))
    change (1:ℝ) ≤ ∑ r in x, travel d none r
    rw [cost]; exact_mod_cast hc
  · exact (cost apart).trans (by norm_num [apart])
  · rintro v ⟨x,hx,rfl⟩
    change (2:ℝ) ≤ ∑ r in x.selected, travel d none r
    rw [cost]; exact_mod_cast needTwo x hx
#print axioms optimalGap
end
end AllocationWitness
