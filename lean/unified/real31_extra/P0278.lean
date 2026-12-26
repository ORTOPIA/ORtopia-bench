import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import Submission

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 5000000
noncomputable section
open Classical WholeReference
attribute [local instance] Classical.propDecidable
open scoped BigOperators

-- The public reference permits availability before the clock origin.
-- Both events occur at nonnegative times and all stations are distinct.
abbrev p : Parameter := ⟨3,1,1,0⟩
def travel (a b : Site p) : ℝ :=
  if a = b then 0 else if a = 0 ∨ b = 0 then 3600 else 1

def d : Input p where
  parent := fun _ => 0
  pickup := fun _ => 1
  dropoff := fun _ => 2
  qty := fun _ => 1
  parentQty := fun _ => 1
  release := fun _ => 0
  deadline := fun _ => 1
  loadTime := fun _ => 0
  unloadTime := fun _ => 0
  origin := fun _ => 0
  available := fun _ => -3600
  capacity := fun _ => 15
  docks := fun _ => 1
  travel := travel
  distance := fun i j => if i = j then 0 else 1
  setup := 0
  penalty := 3600
def first : Visit p := ⟨1,1,0,0,0,[.pickup 0 0]⟩
def last : Visit p := ⟨2,1,1,1,1,[.delivery 0]⟩
def x : Decision p := ⟨fun _ => [first,last], fun _ => 1⟩

theorem leg (i j : Site p) : 0 ≤ d.travel i j := by
  unfold d
  change 0 ≤ travel i j
  unfold travel
  split_ifs <;> norm_num

theorem admitted : (WholeReference.model p).accepts d := by
  refine ⟨fun _ => ?_,fun o => ⟨⟨0,(Fin.eq_zero o).symm⟩,?_⟩,?_, fun i j => ⟨leg i j,?_⟩,fun _ => ?_⟩
  · norm_num [d]
  · rw [Fin.eq_zero o]; norm_num [d,p,Lot,Fin.sum_univ_succ]
  · norm_num [d]
  · norm_num [d]; split <;> norm_num
  · norm_num [d]

theorem offered : (WholeReference.model p).feasible d x := by
  refine ⟨fun t => ?_,fun l => ?_,?_,fun o => ?_⟩
  · simp only [x, first, last, processVisits]
    refine ⟨?_,le_rfl,?_,le_rfl,le_rfl,by simp,[0],?_,?_,le_rfl,?_,le_rfl,le_rfl,
      fun _ => ⟨0,[],rfl⟩,[],?_,rfl⟩
    all_goals norm_num [first,last,d,travel,processEvents, duration, Site,p,Fin.ext_iff]
  · have el : l = 0 := Fin.eq_zero l
    subst l
    simp [visitCount,x,first,last,p,Truck,Fin.sum_univ_succ,isEvent]
  · intro t u i j a b _ hi hj hs _
    have mem (k : Truck p) (m : ℕ) (v : Visit p) (h : (x.routes k).get? m = some v) :
        v = first ∨ v = last := by
      cases m with
      | zero => exact Or.inl (Option.some.inj h).symm
      | succ m => cases m with
        | zero => exact Or.inr (Option.some.inj h).symm
        | succ m => contradiction
    rcases mem _ _ _ hi with rfl|rfl <;> rcases mem _ _ _ hj with rfl|rfl <;>
      norm_num [first,last]
  · have eo : o = 0 := Fin.eq_zero o
    subst o
    refine ⟨⟨0,last,0,by simp [x],by simp [last],rfl,rfl⟩,?_⟩
    rintro z ⟨t,v,l,h,_,_,hv⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at h
    subst z
    rcases h with rfl|rfl <;> norm_num [last,first,x]

theorem cost : (WholeReference.model p).value d x = 2 := by
  change d.penalty * (∑ o, max 0 ((x.completed o - d.deadline o) / 3600)) +
    (∑ t, routeDistance d (d.origin t) (x.routes t)) / (p.extraTrucks+1 : Nat) = (2:ℝ)
  norm_num [x,first,last,d,routeDistance,p,Order,Truck,Site,Fin.sum_univ_succ,Fin.ext_iff]

def flatten (vs : List (Visit p)) :=
  vs.foldl (fun a v => a ++ v.events) ([] : List (Event p))

theorem locate (vs : List (Visit p)) (e : Event p) (h : e ∈ flatten vs) :
    ∃ i : Fin vs.length, ∃ j : Fin (vs.get i).events.length,
      (vs.get i).events.get j = e := by
  have mem (zs : List (Visit p)) (a : List (Event p))
      (hh : e ∈ zs.foldl (fun b v => b ++ v.events) a) :
      e ∈ a ∨ ∃ v ∈ zs, e ∈ v.events := by
    induction zs generalizing a with
    | nil => exact Or.inl hh
    | cons z zs ih =>
      rcases ih (a ++ z.events) hh with ha|⟨v,hv,he⟩
      · rcases List.mem_append.mp ha with le|ri
        · exact Or.inl le
        · exact Or.inr ⟨z, by simp, ri⟩
      · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,he⟩
  rcases mem vs [] h with bad|⟨v,hv,he⟩
  · exact (List.not_mem_nil _ bad).elim
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨i,List.mem_iff_get.mp he⟩

theorem after (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    ∀ i : Fin (y.1 0).length, ((y.1 0).get i).site ≠ 0 → 3600 ≤ ((y.1 0).get i).finish := by
  let vs := y.1 0
  have duration (i : Fin vs.length) : (vs.get i).start ≤ (vs.get i).finish := by
    have h := (hy.2.2.2.1 0 i).1
    change (vs.get i).finish = _ at h
    rw [h]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_right (by norm_num [d])) ?_
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro l _
    norm_num [d]
  have bound (n : ℕ) (h : n < vs.length) :
      (vs.get ⟨n,h⟩).site ≠ 0 → 3600 ≤ (vs.get ⟨n,h⟩).finish := by
    induction n with
    | zero =>
      intro away
      let i : Fin vs.length := ⟨0,h⟩
      have al := hy.1 0 i
      have start := al.2.2.2.2 (0 : Site p) (Or.inl ⟨rfl,rfl⟩)
      have t : d.travel 0 (vs.get i).site = 3600 := by
        change travel 0 (vs.get i).site = 3600
        exact (if_neg (Ne.symm away)).trans (if_pos (Or.inl rfl))
      change _ ≤ (vs.get i).arrival - d.travel 0 (vs.get i).site at start
      rw [t] at start
      have z := le_trans (le_max_right _ _) start
      have a : 0 ≤ (y.2.2.2.1 0 i.val : ℝ) := by exact_mod_cast Nat.zero_le _
      apply le_trans _ (le_trans al.2.2.1 (duration i))
      change 3600 ≤ (vs.get i).arrival
      linarith only [a,z]
    | succ n ih =>
      intro away
      let i : Fin vs.length := ⟨n+1,h⟩
      let j : Fin vs.length := ⟨n,Nat.lt_of_succ_lt h⟩
      have al := hy.1 0 i
      have start := al.2.2.2.2 (vs.get j).site (Or.inr ⟨j,rfl,rfl⟩)
      change _ ≤ (vs.get i).arrival - d.travel (vs.get j).site (vs.get i).site at start
      apply le_trans _ (le_trans al.2.2.1 (duration i))
      change 3600 ≤ (vs.get i).arrival
      by_cases dep : (vs.get j).site = 0
      · have t : d.travel (vs.get j).site (vs.get i).site = 3600 := by
          rw [dep]
          change travel 0 (vs.get i).site = 3600
          exact (if_neg (Ne.symm away)).trans (if_pos (Or.inl rfl))
        rw [t] at start
        have z := le_trans (le_max_right _ _) start
        have a : 0 ≤ (y.2.2.2.1 0 i.val : ℝ) := by exact_mod_cast Nat.zero_le _
        linarith only [a,z]
      · have z := le_trans (le_max_left _ _) start
        rw [if_neg (by simp [i] : i.val ≠ 0)] at z
        rw [Finset.sum_eq_single j] at z
        · rw [if_pos rfl] at z
          exact le_trans (ih j.isLt dep) (le_trans z (sub_le_self _ (leg _ _)))
        · intro u _ hn
          exact if_neg (fun e => hn (Fin.ext (Nat.succ.inj e)))
        · simp
  exact fun i => bound i.val i.isLt

theorem expensive (y : (submitted p).Raw d) (hy : (submitted p).feasible d y) :
    3599 ≤ (submitted p).value d y := by
  have del := (hy.2.2.2.2.2.1 0 0).2.1
  have hit : (Event.delivery 0 : Event p) ∈ flatten (y.1 0) := by
    by_contra absent
    have no (i : Fin (flatten (y.1 0)).length) :
        (flatten (y.1 0)).get i ≠ Event.delivery 0 :=
      fun e => absent (e ▸ List.get_mem _ _ i.isLt)
    have owner : y.2.1 0 = 0 := Fin.eq_zero _
    rw [if_pos owner] at del
    change (∑ i : Fin (flatten (y.1 0)).length, if (flatten (y.1 0)).get i =
      (Event.delivery 0 : Event p) then (1:ℝ) else 0) = 1 at del
    simp only [if_neg (no _), Finset.sum_const_zero] at del
    exact zero_ne_one del
  obtain ⟨i,j,ev⟩ := locate _ _ hit
  have site : ((y.1 0).get i).site = 2 := ((hy.2.2.1 0 i j 0).2 ev).2.2
  have away : ((y.1 0).get i).site ≠ 0 := by rw [site]; decide
  have finish := hy.2.2.2.2.2.2.2.2.2.1 0 i j 0 ev
  have lo := (hy.2.2.2.2.2.2.2.2.2.2 0).1 0 rfl
  have done : (3600:ℝ) ≤ y.2.2.2.2.2.2.1 0 :=
    le_trans (after y hy i away) (le_trans (le_of_eq finish.symm) lo)
  unfold submitted
  dsimp only
  rw [Fin.sum_univ_one]
  apply le_add_of_le_of_nonneg
  · rw [max_eq_left (by change 0 ≤ (y.2.2.2.2.2.2.1 0 - (1:ℝ)) / 3600; linarith)]
    change (3599:ℝ) ≤ 3600 * ((y.2.2.2.2.2.2.1 0 - (1:ℝ)) / 3600)
    linarith
  · apply div_nonneg _ (by norm_num [p])
    apply Finset.sum_nonneg
    intro t _
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro f _
    split
    · exact (admitted.2.2.2.1 _ _).2
    · exact le_rfl

theorem threshold31 :
    (WholeReference.model p).accepts d ∧ (WholeReference.model p).sense = .min ∧
    (submitted p).sense = .min ∧
    (∃ a, (WholeReference.model p).feasible d a ∧ (WholeReference.model p).value d a = 2) ∧
    (∀ b, (submitted p).feasible d b → 3599 ≤ (submitted p).value d b) :=
  ⟨admitted,rfl,rfl,⟨x,offered,cost⟩,expensive⟩
theorem graph31 : ¬ (∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q)) := by
  intro h
  apply PlanGraph.refOnly (a:=WholeReference.model p) (b:=submitted p) d x admitted offered _ (h p)
  rintro ⟨y,hy,_,hv⟩
  have low := expensive y hy
  rw [hv,cost] at low
  norm_num at low
end

