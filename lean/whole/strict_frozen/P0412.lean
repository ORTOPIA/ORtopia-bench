import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.PushNeg
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

abbrev Moves (p : Parameter) := ∀ _ : Sc p, (l : Line p) → Train l → Visit l → (m : Line p) → Visit m → ℕ
abbrev Waits (p : Parameter) := ∀ _ : Sc p, (l : Line p) → Visit l → ℕ → ℕ
abbrev Extras (p : Parameter) := Moves p × Waits p

def calendar (d : Input p) (x : Plan p) :=
  (∀ l, d.lowCount l ≤ x.count l ∧ x.count l ≤ d.highCount l ∧
    x.count l = ∑ k : Train l, if k.val < x.count l then 1 else 0) ∧
  (∀ l (k : Train l), let a := x.depart l k
                     let b : ℕ := if k.val < x.count l then 1 else 0
                     (∑ t : Tick p, if a=t.val.succ then 1 else 0) = b ∧
                     a = (∑ t : Tick p, if a=t.val.succ then t.val.succ else 0) ∧ a ≤ p.periods*b) ∧
  (∀ l (t : Tick p), (∑ k : Train l, if x.depart l k=t.val.succ then 1 else 0 : ℕ) ≤ 1) ∧
  (∀ l (k : Train l), k.val = 0 ∧ k.val < d.highCount l →
    let b : ℕ := if k.val < x.count l then 1 else 0
    d.lowGap l*b ≤ x.depart l k ∧ x.depart l k ≤ d.highGap l*b) ∧
  (∀ l (h k : Train l), h.val.succ=k.val ∧ k.val < d.highCount l →
    let b : ℕ := if k.val < x.count l then 1 else 0
    (if h.val < x.count l then 1 else 0) ≥ b ∧ x.depart l k ≤ x.depart l h + d.highGap l ∧
    x.depart l k + (p.periods+d.lowGap l)*(1-b) ≥ x.depart l h + d.lowGap l) ∧
  (∀ l i m j w, d.walk l i m j = some w →
    let h := (d.offset l i : ℤ) - d.dwell l i + w - d.offset m j
    ∀ k : Train l, let a := x.depart l k
                   let b : ℕ := if k.val < x.count l then 1 else 0
                   (∑ t : Tick p, if (t.val.succ:ℤ)+h = (a:ℤ)+h then 1 else 0) = b ∧
                   (∑ t : Tick p, if (t.val.succ:ℤ)+h = (a:ℤ)+h then (t.val.succ:ℤ)+h else 0) =
                     (a:ℤ)+h*b) ∧
  ∀ l i m j, d.walk l i m j ≠ none →
    ∀ t : Tick p, (∑ k : Train l, if x.depart l k=t.val.succ then 1 else 0 : ℕ) ≤ 1

def onboard (d : Input p) (x : Plan p) :=
  ∀ s l (k : Train l) (i : Visit l),
    let n := ∑ j : Visit l, if j.val.succ=i.val then x.load s l k j else 0
    let a := x.alight s l k i
    let b := x.board s l k i
    d.alightFraction s l i*n ≤ a ∧ (a:ℝ)-1 < d.alightFraction s l i*n ∧ a ≤ n ∧
    b = (∑ t : Tick p, if x.depart l k = t.val.succ then b else 0) ∧
    (∀ t : Tick p, (if x.depart l k=t.val.succ then b else 0) ≤
      d.cap l*(if x.depart l k=t.val.succ then 1 else 0)) ∧
    b+n ≤ d.cap l+a ∧ x.load s l k i = n-a+b ∧ x.load s l k i ≤ d.cap l ∧
    (i.val.succ=p.visits l → b=0 ∧ x.load s l k i=0) ∧
    (k.val ≥ x.count l → b=0 ∧ a=0 ∧ x.load s l k i=0)

def transfers (d : Input p) (x : Plan p) (z : Moves p) :=
  ∀ s l k i, let a := x.alight s l k i
             (∀ m j, let n := z s l k i m j
                     (if d.walk l i m j ≠ none then
                       (n:ℝ) ≤ d.fraction l i m j*a ∧ d.fraction l i m j*a < (n:ℝ)+1
                      else n=0) ∧ (k.val ≥ x.count l → n=0)) ∧
             (∑ m, ∑ j : Visit m, z s l k i m j) ≤ a

def moved (d : Input p) (x : Plan p) : Moves p :=
  fun s l k i m j => transferQty d x s l i m j k

def entry (d : Input p) (x : Plan p) (z : Moves p) (s : Sc p) (m : Line p) (j : Visit m) (n : ℕ) :=
  ∑ l, ∑ i : Visit l, ∑ k : Train l,
    if k.val < x.count l ∧ ∃ w, d.walk l i m j = some w ∧
        let t := boardAt d x l k i - d.dwell l i + w - d.offset m j
        if n=0 then t ≤ 0 else t=(n:ℤ)
    then z s l k i m j else 0
def exitAt (x : Plan p) (s : Sc p) (l : Line p) (i : Visit l) (n : ℕ) :=
  ∑ k : Train l, if x.depart l k=n then x.board s l k i else 0
def recursion (d : Input p) (x : Plan p) (z : Moves p) (q : Waits p) :=
  ∀ s m j, q s m j 0 = 0 + entry d x z s m j 0 ∧
    ∀ t : Tick p, let n := q s m j t.val + d.arrival s m j t + entry d x z s m j t.val.succ
                  exitAt x s m j t.val.succ ≤ n ∧ q s m j t.val.succ = n - exitAt x s m j t.val.succ

def alightAt (d : Input p) (x : Plan p) (l : Line p) (k : Train l) (i : Visit l) :=
  ((x.depart l k+d.offset l i:ℕ):ℤ)-d.dwell l i

def conservation (d : Input p) (x : Plan p) (z : Moves p) :=
  ∀ s (t : ℤ),
  let a := ∑ l, ∑ i : Visit l, ∑ u : Tick p,
    if ((u.val.succ+d.offset l i:ℕ):ℤ) ≤ t then (d.arrival s l i u:ℤ) else 0
  let b := ∑ l, ∑ k : Train l, ∑ i : Visit l,
    if alightAt d x l k i ≤ t then (x.alight s l k i:ℤ) else 0
  let c := ∑ l, ∑ k : Train l, ∑ i : Visit l,
    if ((x.depart l k+d.offset l i:ℕ):ℤ) ≤ t then (x.board s l k i:ℤ) else 0
  let e := ∑ l, ∑ k : Train l, ∑ i : Visit l,
    if alightAt d x l k i ≤ t then (∑ m, ∑ j : Visit m, (z s l k i m j:ℤ)) else 0
  let f := ∑ l, ∑ k : Train l, ∑ i : Visit l, ∑ m, ∑ j : Visit m,
    if ∃ w, d.walk l i m j = some w ∧ alightAt d x l k i+w ≤ t then (z s l k i m j:ℤ) else 0
  let g := ∑ l, ∑ k : Train l, ∑ i : Visit l, ∑ m, ∑ j : Visit m,
    if alightAt d x l k i ≤ t ∧ ∃ w, d.walk l i m j = some w ∧ t < alightAt d x l k i+w
    then (z s l k i m j:ℤ) else 0
  a = b-e+(a+f-c)+(c-b)+g

theorem unpack (d : Input p) (x : Plan p) (z : Extras p) :
    (submitted p).feasible d (x,z) ↔ calendar d x ∧ onboard d x ∧ transfers d x z.1 ∧
      recursion d x z.1 z.2 ∧ conservation d x z.1 := by
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l⟩
    exact ⟨⟨a,b,c,e,f,g,h⟩,i,j,k,l⟩
  · rintro ⟨⟨a,b,c,e,f,g,h⟩,i,j,k,l⟩
    exact ⟨a,b,c,e,f,g,h,i,j,k,l⟩

theorem active {d : Input p} {x : Plan p} (h : timetable d x) (l : Line p) (k : Train l)
    (a : k.val < x.count l) : 1 ≤ x.depart l k ∧ x.depart l k ≤ p.periods := by
  have r := h.2 l k
  rw [if_pos a] at r
  exact ⟨r.1,r.2.1⟩

theorem idle {d : Input p} {x : Plan p} (h : timetable d x) (l : Line p) (k : Train l)
    (a : ¬ k.val < x.count l) : x.depart l k = 0 := by
  simpa [a] using h.2 l k

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

variable {d : Input p} {x : Plan p}

theorem tickSum {n a : ℕ} (lo : 1 ≤ a) (hi : a ≤ n) {E : Type} [AddCommMonoid E] (f : ℕ → E) :
    (∑ t : Fin n, if a=t.val.succ then f t.val.succ else 0) = f a := by
  let u : Fin n := ⟨a-1,by omega⟩
  have eq : u.val.succ = a := by dsimp [u]; omega
  rw [Finset.sum_eq_single u]
  · rw [eq,if_pos rfl]
  · intro t _ ne
    exact if_neg (fun h => ne (Fin.ext (Nat.succ.inj (h.symm.trans eq.symm))))
  · simp

theorem totalCount {a n : ℕ} (h : a ≤ n) :
    (∑ k : Fin n, if k.val < a then 1 else 0 : ℕ) = a := by
  induction n generalizing a with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,Fin.val_succ,Nat.succ_lt_succ_iff]
      rw [ih (Nat.le_of_succ_le_succ h),Nat.add_comm]

theorem increasing (hd : valid d) (h : timetable d x) (l : Line p) (i j : Train l)
    (hi : i.val < j.val) (hj : j.val < x.count l) : x.depart l i < x.depart l j := by
  have pos := (hd.2.2.2.2.1 l).2.2.2.1
  obtain ⟨j,hj'⟩ := j
  change i.val < j at hi
  change j < x.count l at hj
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ j ih =>
    let b : Train l := ⟨j+1,hj'⟩
    let a : Train l := ⟨j,by omega⟩
    have r := h.2 l b
    rw [if_pos (show b.val < x.count l from hj)] at r
    have step : x.depart l a < x.depart l b :=
      lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (r.2.2.2 a rfl).1
    rcases lt_or_eq_of_le (show i.val ≤ j by omega) with before|eq
    · exact lt_trans (ih a.isLt before (by omega)) step
    · rw [show i = a from Fin.ext eq]
      exact step

theorem unitDepart (hd : valid d) (h : timetable d x) (l : Line p) (t : Tick p) :
    (∑ k : Train l, if x.depart l k=t.val.succ then 1 else 0 : ℕ) ≤ 1 := by
  have used (k : Train l) (e : x.depart l k=t.val.succ) : k.val < x.count l := by
    by_contra a
    have r := idle h l k a
    omega
  by_cases ex : ∃ k, x.depart l k=t.val.succ
  · obtain ⟨k,e⟩ := ex
    rw [Finset.sum_eq_single k]
    · rw [if_pos e]
    · intro j _ ne
      refine if_neg (fun r => ?_)
      rcases lt_or_gt_of_ne (show j.val ≠ k.val from fun e' => ne (Fin.ext e')) with hj | hk
      · exact (ne_of_lt (increasing hd h l j k hj (used k e))) (r.trans e.symm)
      · exact (ne_of_lt (increasing hd h l k j hk (used j r))) (e.trans r.symm)
    · simp
  · push_neg at ex
    simp [ex]

theorem shiftSum (h : timetable d x) (l : Line p) (k : Train l) (z : ℤ) :
    let a := x.depart l k
    let b : ℕ := if k.val < x.count l then 1 else 0
    (∑ t : Tick p, if (t.val.succ:ℤ)+z = (a:ℤ)+z then 1 else 0) = b ∧
    (∑ t : Tick p, if (t.val.succ:ℤ)+z = (a:ℤ)+z then (t.val.succ:ℤ)+z else 0) =
      (a:ℤ)+z*b := by
  have e (t : Tick p) : ((t.val.succ:ℤ)+z = (x.depart l k:ℤ)+z) ↔ x.depart l k=t.val.succ := by omega
  dsimp only
  simp only [e]
  by_cases u : k.val < x.count l
  · obtain ⟨lo,hi⟩ := active h l k u
    rw [if_pos u,tickSum lo hi (fun _ => (1:ℕ)), tickSum lo hi (fun n => (n:ℤ)+z)]
    simp
  · simp [u,idle h l k u]

theorem schedule (hd : valid d) : calendar d x ↔ timetable d x := by
  constructor
  · rintro ⟨a,b,_,c,g,_,_⟩
    refine ⟨fun l => ⟨(a l).1,(a l).2.1⟩,?_⟩
    intro l k
    have bd := b l k
    dsimp only at bd
    by_cases used : k.val < x.count l
    · rw [if_pos used] at bd ⊢
      have pos : 1 ≤ x.depart l k := by
        by_contra n
        have zero : x.depart l k = 0 := by omega
        simp [zero] at bd
      have top := lt_of_lt_of_le used (a l).2.1
      refine ⟨pos,by simpa using bd.2.2,?_,?_⟩
      · intro z
        simpa [used] using c l k ⟨z,top⟩
      · intro j e
        have t := g l j k ⟨e,top⟩
        simp [used] at t
        exact ⟨t.2.2,t.2.1⟩
    · rw [if_neg used] at bd ⊢
      simpa using bd.2.2
  · intro h
    refine ⟨fun l => ⟨(h.1 l).1,(h.1 l).2,(totalCount (le_trans (h.1 l).2
      (hd.2.2.2.2.1 l).2.2.1)).symm⟩,?_,unitDepart hd h,?_,?_,
      fun l _ _ _ _ _ k => shiftSum h l k _,fun l _ _ _ _ => unitDepart hd h l⟩
    · intro l k
      by_cases a : k.val < x.count l
      · obtain ⟨lo,hi⟩ := active h l k a
        dsimp only
        rw [if_pos a,tickSum lo hi (fun _ => (1:ℕ)),tickSum lo hi (fun n => n)]
        simp [hi]
      · simp [a,idle h l k a]
    · intro l k e
      by_cases a : k.val < x.count l
      · have r := h.2 l k
        rw [if_pos a] at r
        simpa [a] using r.2.2.1 e.1
      · simp [a,idle h l k a]
    · intro l j k e
      by_cases a : k.val < x.count l
      · have r := h.2 l k
        rw [if_pos a] at r
        have prev : j.val < x.count l := by have := e.1; omega
        have u := r.2.2.2 j e.1
        simp [a,prev,u.1,u.2]
      · have bound : x.depart l j ≤ p.periods := by
          by_cases b : j.val < x.count l
          · exact (active h l j b).2
          · simp [idle h l j b]
        simp [a,idle h l k a,bound]

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

variable {d : Input p} {x : Plan p} {z : Moves p}

theorem movedUnique (hd : valid d) (hz : transfers d x z) : z = moved d x := by
  funext s l k i m j
  have h := ((hz s l k i).1 m j).1
  unfold moved transferQty
  split at h
  · exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) h.1)).mpr h).symm
  · rename_i e
    rw [h,((hd.2.2.2.2.2.2.1 l i m j).2.2 (not_not.mp e)),zero_mul,Nat.floor_zero]

theorem movedValid (hd : valid d) (h : passengerFlow d x) : transfers d x (moved d x) := by
  intro s l k i
  dsimp only [moved,transferQty]
  constructor
  · intro m j
    have r := hd.2.2.2.2.2.2.1 l i m j
    constructor
    · split
      · exact (Nat.floor_eq_iff (mul_nonneg r.1 (Nat.cast_nonneg _))).mp rfl
      · rename_i e
        rw [r.2.2 (not_not.mp e),zero_mul,Nat.floor_zero]
    · intro e
      have a := h.1 s l k i
      rw [if_neg (not_lt.mpr e)] at a
      simp [a.2.1]
  · have bound : ((∑ m, ∑ j : Visit m, ⌊d.fraction l i m j * x.alight s l k i⌋₊ : ℕ):ℝ) ≤
        (x.alight s l k i : ℝ) := by
      simp only [Nat.cast_sum]
      apply le_trans _ (show (∑ m, ∑ j : Visit m, d.fraction l i m j) * x.alight s l k i ≤
          (x.alight s l k i : ℝ) from mul_le_of_le_one_left (Nat.cast_nonneg _) (hd.2.2.2.2.2.2.2 l i))
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun j _ =>
        Nat.floor_le (mul_nonneg (hd.2.2.2.2.2.2.1 l i m j).1 (Nat.cast_nonneg _))))
    exact Nat.cast_le.mp bound

/-- Each transfer has either arrived by the specified instant or is
    still walking. No queue formula or nonzero walking time is assumed. -/
theorem partitionWalk (hz : transfers d x z) : conservation d x z := by
  intro s t
  have splitWalk :
      (∑ l, ∑ k : Train l, ∑ i : Visit l,
        if alightAt d x l k i ≤ t then (∑ m, ∑ j : Visit m, (z s l k i m j:ℤ)) else 0) =
      (∑ l, ∑ k : Train l, ∑ i : Visit l, ∑ m, ∑ j : Visit m,
        if ∃ w, d.walk l i m j = some w ∧ alightAt d x l k i+w ≤ t then (z s l k i m j:ℤ) else 0) +
      (∑ l, ∑ k : Train l, ∑ i : Visit l, ∑ m, ∑ j : Visit m,
        if alightAt d x l k i ≤ t ∧ ∃ w, d.walk l i m j = some w ∧ t < alightAt d x l k i+w
        then (z s l k i m j:ℤ) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => ?_
    by_cases h : alightAt d x l k i ≤ t
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
      cases e : d.walk l i m j with
      | none =>
        have nil := ((hz s l k i).1 m j).1
        simp [e] at nil
        simp [nil]
      | some w =>
        by_cases b : alightAt d x l k i + w ≤ t
        · simp [h,b,not_lt.mpr b]
        · simp [h,b,lt_of_not_ge b]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => ?_
      have no : ¬ ∃ w, d.walk l i m j = some w ∧ alightAt d x l k i+w ≤ t := by
        rintro ⟨w,_,hw⟩
        omega
      simp [no,h]
  dsimp only
  rw [splitWalk]
  ring

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

variable {d : Input p} {x : Plan p}

theorem ceilRule {r : ℝ} {n : ℕ} (h : 0 ≤ r) :
    n = ⌈r⌉₊ ↔ r ≤ n ∧ (n:ℝ)-1 < r := by
  cases n with
  | zero =>
    simp [eq_comm,Nat.ceil_eq_zero,show (-1:ℝ) < r from lt_of_lt_of_le (by norm_num) h]
  | succ n =>
    rw [eq_comm,Nat.ceil_eq_iff (Nat.succ_ne_zero n)]
    simp [and_comm]

theorem incomingEq {u a n b c : ℕ} (ha : a ≤ n) (cap : u ≤ c) (eq : u+a=n+b) :
    b+n ≤ c+a ∧ u=n-a+b := by omega

theorem restoreLoad {u a n b : ℕ} (ha : a ≤ n) (eq : u=n-a+b) : u+a=n+b := by omega

theorem loadRules (hd : valid d) (tm : timetable d x) (h : passengerFlow d x) : onboard d x := by
  intro s l k i
  dsimp only
  simp only [Nat.succ_eq_add_one]
  have r := h.1 s l k i
  by_cases hk : k.val < x.count l
  · rw [if_pos hk] at r
    dsimp only at r
    obtain ⟨eq,le,flow,cap,last,_⟩ := r
    have pair := (ceilRule (mul_nonneg (hd.2.2.2.2.2.1 s l i).1 (Nat.cast_nonneg _))).mp eq
    have bound : x.board s l k i ≤ d.cap l := by omega
    obtain ⟨lo,hi⟩ := active tm l k hk
    refine ⟨pair.1,pair.2,le,(tickSum lo hi (fun _ => x.board s l k i)).symm,?_,(incomingEq le cap flow).1,
      (incomingEq le cap flow).2,cap,?_,by omega⟩
    · intro t
      split <;> simp [bound]
    · intro e
      have := last e
      omega
  · rw [if_neg hk] at r
    have allZero (j : Visit l) : x.load s l k j = 0 := by
      have a := h.1 s l k j
      rw [if_neg hk] at a
      exact a.2.2
    norm_num [r.1,r.2.1,allZero]

theorem canBoard (q : ∀ s l i t, 0 ≤ queue d x s l i t true)
    (s : Sc p) (l : Line p) (k : Train l) (i : Visit l) (hk : k.val < x.count l) :
    (x.board s l k i:ℤ) ≤ queue d x s l i (boardAt d x l k i) false := by
  let t := boardAt d x l k i
  have bound : (∑ j : Train l, if j.val < x.count l ∧
        (boardAt d x l j i < t ∨ false = true ∧ boardAt d x l j i = t) then (x.board s l j i:ℤ) else 0) +
      (x.board s l k i:ℤ) ≤ ∑ j : Train l, if j.val < x.count l ∧
        (boardAt d x l j i < t ∨ true = true ∧ boardAt d x l j i = t) then (x.board s l j i:ℤ) else 0 := by
    have term : (x.board s l k i:ℤ) = ∑ j : Train l, if k=j then (x.board s l j i:ℤ) else 0 := by simp
    rw [term,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases e : k=j
    · subst j; simp [t,hk]
    · simp only [if_neg e]
      simp only [Bool.false_eq_true,true_and,false_and,or_false,add_zero]
      split_ifs <;> omega
  have r := q s l i t
  unfold queue at r ⊢
  dsimp only [t] at *
  omega

theorem toFlow (hd : valid d) (h : onboard d x)
    (q : ∀ s l i t, 0 ≤ queue d x s l i t true) : passengerFlow d x := by
  refine ⟨?_,q⟩
  intro s l k i
  obtain ⟨a,b,c,_,_,_,e,f,g,z⟩ := h s l k i
  split
  · rename_i u
    dsimp only
    simp only [Nat.succ_eq_add_one] at a b c e g
    exact ⟨(ceilRule (mul_nonneg (hd.2.2.2.2.2.1 s l i).1 (Nat.cast_nonneg _))).mpr ⟨a,b⟩,c,
      restoreLoad c e,f,fun t => (g t).2,canBoard q s l k i u⟩
  · exact z (by omega)

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

variable {d : Input p} {x : Plan p}

def atTick (d : Input p) (x : Plan p) (s : Sc p) (m : Line p) (j : Visit m) (n : ℕ) :=
  queue d x s m j ((n + d.offset m j : ℕ) : ℤ) true

theorem initTick (tm : timetable d x) (s : Sc p) (m : Line p) (j : Visit m) :
    atTick d x s m j 0 = (entry d x (moved d x) s m j 0:ℤ) := by
  have nol (k : Train m) : ¬(k.val < x.count m ∧
      (boardAt d x m k j < ((0 + d.offset m j:ℕ):ℤ) ∨
       True ∧ boardAt d x m k j = ((0 + d.offset m j:ℕ):ℤ))) := by
    rintro ⟨h,g⟩
    have a := (active tm m k h).1
    unfold boardAt at g
    omega
  have start (t : Tick p) :
      ¬ (((t.val+1+d.offset m j:ℕ):ℤ) ≤ ((0+d.offset m j:ℕ):ℤ)) := by omega
  unfold atTick queue entry moved
  simp only [nol,start,if_false,Finset.sum_const_zero,sub_zero,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [zero_add]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
  cases d.walk l i m j with
  | none => simp
  | some w => simp [sub_nonpos]

theorem changeTime (tm : timetable d x) (s : Sc p) (m : Line p) (j : Visit m) (t : Tick p) :
    atTick d x s m j t.val.succ =
      atTick d x s m j t.val + d.arrival s m j t +
        (entry d x (moved d x) s m j t.val.succ:ℤ) - exitAt x s m j t.val.succ := by
  let v := d.offset m j
  let tau := ((t.val + v:ℕ):ℤ)
  let tau' := ((t.val.succ + v:ℕ):ℤ)
  let fresh (r : ℤ) := ∑ u : Tick p, if ((u.val+1+v:ℕ):ℤ) ≤ r then (d.arrival s m j u:ℤ) else 0
  let via (r : ℤ) := ∑ l, ∑ i : Visit l, ∑ k : Train l, match d.walk l i m j with
    | none => (0:ℤ)
    | some w => if k.val < x.count l ∧ boardAt d x l k i - d.dwell l i + w ≤ r
                then (transferQty d x s l i m j k:ℤ) else 0
  let out (r : ℤ) := ∑ k : Train m, if k.val < x.count m ∧
       (boardAt d x m k j < r ∨ true = true ∧ boardAt d x m k j = r) then (x.board s m k j:ℤ) else 0
  have da : fresh tau' = fresh tau + d.arrival s m j t := by
    have u : (d.arrival s m j t:ℤ) = ∑ i : Tick p, if t=i then (d.arrival s m j i:ℤ) else 0 := by simp
    dsimp only [fresh]
    rw [u,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.ext_iff]
    dsimp [tau,tau']
    split_ifs <;> omega
  have db : via tau' = via tau + (entry d x (moved d x) s m j t.val.succ:ℤ) := by
    dsimp only [via,entry,moved]
    simp only [Nat.cast_sum,← Finset.sum_add_distrib,Nat.cast_ite,Nat.cast_zero]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
    cases d.walk l i m j with
    | none => simp
    | some w =>
      simp [tau,tau',v]
      split_ifs <;> omega
  have dc : out tau' = out tau + (exitAt x s m j t.val.succ:ℤ) := by
    dsimp only [out,exitAt]
    simp only [Nat.cast_sum,← Finset.sum_add_distrib,Nat.cast_ite,Nat.cast_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k.val < x.count m
    · simp [h,tau,tau',boardAt,v]
      split_ifs <;> omega
    · simp [h,idle tm m k h]
  change fresh tau'+via tau'-out tau' = fresh tau+via tau-out tau + _ + _ - _
  rw [da,db,dc]
  ring

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

variable {d : Input p} {x : Plan p}

theorem samples (tm : timetable d x) (q : Waits p) :
    recursion d x (moved d x) q ↔
      ∀ s m j n, n ≤ p.periods → (q s m j n:ℤ) = atTick d x s m j n := by
  constructor
  · intro h s m j n hn
    induction n with
    | zero => rw [(h s m j).1,zero_add,initTick tm]
    | succ n ih =>
      let t : Tick p := ⟨n,hn⟩
      have ht := (h s m j).2 t
      change (q s m j t.val.succ:ℤ) = atTick d x s m j t.val.succ
      rw [ht.2, Nat.cast_sub ht.1, Nat.cast_add,Nat.cast_add,changeTime tm,ih (by omega)]
  · intro h s m j
    refine ⟨?_,?_⟩
    · have g := h s m j 0 (Nat.zero_le _)
      rw [initTick tm] at g
      omega
    · intro t
      have e := h s m j t.val.succ t.isLt
      rw [changeTime tm,← h s m j t.val (le_of_lt t.isLt)] at e
      dsimp only
      omega

theorem sampleAll (tm : timetable d x)
    (nonneg : ∀ s m j n, n ≤ p.periods → 0 ≤ atTick d x s m j n) :
    ∀ s m j t, 0 ≤ queue d x s m j t true := by
  intro s m j t
  have proved (k : Train m) (a : k.val < x.count m) :
      (d.offset m j:ℤ) < boardAt d x m k j ∧
      boardAt d x m k j ≤ ((p.periods + d.offset m j:ℕ):ℤ) := by
    obtain ⟨lo,hi⟩ := active tm m k a
    unfold boardAt
    omega
  by_cases low : t < d.offset m j
  · have empty (k : Train m) : ¬ (k.val < x.count m ∧
        (boardAt d x m k j < t ∨ True ∧ boardAt d x m k j = t)) := by
      rintro ⟨h,g⟩
      have a := (proved k h).1
      omega
    unfold queue
    simp only [empty,if_false,Finset.sum_const_zero,sub_zero]
    apply add_nonneg
    · exact Finset.sum_nonneg (fun _ _ => by split <;> omega)
    · refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
      cases d.walk l i m j <;> simp
      split <;> exact Int.ofNat_nonneg _
  by_cases high : t ≤ ((p.periods + d.offset m j:ℕ):ℤ)
  · let n := (t-d.offset m j).toNat
    have exactN : (n:ℤ) = t-d.offset m j := Int.toNat_of_nonneg (by omega)
    have nbd : n ≤ p.periods := by omega
    have eq : ((n+d.offset m j:ℕ):ℤ)=t := by omega
    have h := nonneg s m j n nbd
    unfold atTick at h
    rwa [eq] at h
  · apply le_trans (nonneg s m j p.periods le_rfl)
    unfold atTick queue
    apply sub_le_sub
    · apply add_le_add
      · refine Finset.sum_le_sum fun u _ => ?_
        split_ifs <;> omega
      · refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        cases d.walk l i m j with
        | none => exact le_rfl
        | some w => dsimp only; split_ifs <;> first | exact Int.ofNat_nonneg _ | omega
    · refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : k.val < x.count m
      · have r := (proved k h).2
        simp only [h,true_and,or_iff_not_imp_left]
        split_ifs <;> omega
      · simp [h]

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}
def route (d : Input p) (y : Plan p) := ∑ l, d.cost l * y.count l

def net (d : Input p) (y : Plan p) (z : Extras p) (s : Sc p) : ℝ :=
  let qT := ∑ l, ∑ i : Visit l, z.2 s l i p.periods
  let late := ∑ m, ∑ j : Visit m, ∑ l, ∑ i : Visit l, ∑ k : Train l,
    if k.val < y.count l ∧ ∃ w, d.walk l i m j = some w ∧
       let dt := (d.offset l i : ℤ) - d.dwell l i + w - d.offset m j
       let atEnd := (y.depart l k : ℤ) + dt
       atEnd ≥ (p.periods : ℤ)+1 ∧ atEnd ≤ (p.periods : ℤ)+dt
    then z.1 s l k i m j else 0
  (d.step / 2) * ((∑ l, ∑ i : Visit l, ∑ t, d.arrival s l i t : ℕ) : ℝ) +
  d.step * ((∑ l, ∑ i : Visit l, ∑ t : Tick p, if t.val.succ < p.periods then z.2 s l i t.val.succ else 0 : ℕ) : ℝ) +
  d.terminalWeight * ((qT + late : ℕ) : ℝ)

theorem bill (d : Input p) (y : Plan p) (z : Extras p) :
    (submitted p).value d (y,z) =
      route d y + d.passengerWeight * ∑ i, d.prob i * net d y z i := rfl


def later (d : Input p) (y : Plan p) (z : Moves p) (s : Sc p) (m : Line p) (j : Visit m) : ℕ :=
  ∑ l, ∑ i : Visit l, ∑ k : Train l,
    if k.val < y.count l ∧ ∃ w, d.walk l i m j = some w ∧
       let dt := (d.offset l i : ℤ) - d.dwell l i + w - d.offset m j
       let atEnd := (y.depart l k : ℤ) + dt
       atEnd ≥ (p.periods : ℤ)+1 ∧ atEnd ≤ (p.periods : ℤ)+dt
    then z s l k i m j else 0

variable {d : Input p} {x : Plan p}

/-- People still walking at the last sample are charged once, at the
    final station. Inactive trains never enter either boarding sum. -/
theorem terminal (tm : timetable d x) (pf : passengerFlow d x)
    (s : Sc p) (m : Line p) (j : Visit m) :
    finalQueue d x s m j = atTick d x s m j p.periods + later d x (moved d x) s m j := by
  have arr (u : Tick p) : ((u.val+1+d.offset m j:ℕ):ℤ) ≤
      ((p.periods+d.offset m j:ℕ):ℤ) := by omega
  have bo (k : Train m) :
      (if k.val < x.count m ∧
        (boardAt d x m k j < ((p.periods+d.offset m j:ℕ):ℤ) ∨ True ∧
        boardAt d x m k j = ((p.periods+d.offset m j:ℕ):ℤ))
       then (x.board s m k j:ℤ) else 0) = (x.board s m k j:ℤ) := by
    by_cases a : k.val < x.count m
    · have h := (active tm m k a).2
      apply if_pos
      unfold boardAt
      simp only [a,true_and]
      omega
    · have h := pf.1 s m k j
      rw [if_neg a] at h
      simp [a,h.1]
  unfold finalQueue atTick queue later moved
  simp only [arr,if_true,bo,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [sub_add_eq_add_sub,add_assoc]
  apply congrArg (fun z : ℤ => z - ∑ k : Train m, (x.board s m k j:ℤ))
  apply congrArg (fun z : ℤ => (∑ u, (d.arrival s m j u:ℤ)) + z)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
  cases d.walk l i m j with
  | none => simp
  | some w =>
    by_cases a : k.val < x.count l
    · have h := (active tm l k a).2
      simp [a,boardAt]
      split_ifs <;> omega
    · simp [a]

theorem billing (tm : timetable d x) (pf : passengerFlow d x)
    (q : Waits p) (hq : ∀ s m j n, n ≤ p.periods → (q s m j n:ℤ) = atTick d x s m j n)
    (s : Sc p) : net d x (moved d x,q) s = waiting d x s := by
  have before (l : Line p) (i : Visit l) (t : Tick p) :
      (q s l i t.val.succ : ℝ) =
        (queue d x s l i (t.val+1+d.offset l i:ℕ) true:ℝ) := by
    exact_mod_cast hq s l i t.val.succ t.isLt
  have final (m : Line p) (j : Visit m) :
      (finalQueue d x s m j:ℝ) = (q s m j p.periods:ℝ) +
        (later d x (moved d x) s m j:ℝ) := by
    rw [terminal tm pf,← hq s m j p.periods le_rfl]
    push_cast
    rfl
  change (d.step / 2) * ((∑ l, ∑ i : Visit l, ∑ t, d.arrival s l i t : ℕ) : ℝ) +
    d.step * ((∑ l, ∑ i : Visit l, ∑ t : Tick p, if t.val.succ < p.periods then q s l i t.val.succ else 0 : ℕ) : ℝ) +
    d.terminalWeight * (((∑ m, ∑ j : Visit m, q s m j p.periods) +
        (∑ m, ∑ j : Visit m, later d x (moved d x) s m j):ℕ):ℝ) = _
  simp only [waiting,final,Finset.sum_add_distrib,Nat.cast_add,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_zero,before]

end
end TrainGraph


open WholeReference PlanGraph
open scoped BigOperators
namespace TrainGraph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 5200
variable {p : Parameter}

/-- No domain alignment. Compare the original transfer and queue variables
    on every instance accepted by the published model. -/
theorem exactCost (d : Input p) (x : Plan p) (tm : timetable d x) (flow : passengerFlow d x)
    (q : Waits p) (recq : recursion d x (moved d x) q) :
    (submitted p).value d (x,(moved d x,q)) = (model p).value d x := by
  rw [bill]
  simp only [billing tm flow q ((samples tm q).mp recq)]
  rfl

theorem equivalent (p : Parameter) : Equivalent (model p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd y v
  change valid d at hd
  constructor
  · rintro ⟨x,⟨tm,pf⟩,obs,cost⟩
    let q : Waits p := fun s m j n => (atTick d x s m j n).toNat
    have recq : recursion d x (moved d x) q :=
      (samples tm q).mpr fun s m j n _ => Int.toNat_of_nonneg (pf.2 s m j _)
    have ht := movedValid hd pf
    refine ⟨(x,moved d x,q),(unpack _ _ _).mpr ?_,obs,(exactCost d x tm pf q recq).trans cost⟩
    exact ⟨(schedule hd).mpr tm,loadRules hd tm pf,ht,recq,partitionWalk ht⟩
  · rintro ⟨⟨x,z,q⟩,h,obs,cost⟩
    obtain ⟨cal,load,move,recq,_⟩ := (unpack _ _ _).mp h
    have equal : z = moved d x := movedUnique hd move
    subst z
    have tm := (schedule hd).mp cal
    have nn : ∀ s m j n, n ≤ p.periods → 0 ≤ atTick d x s m j n := by
      intro s m j n hn
      rw [← (samples tm q).mp recq s m j n hn]
      exact Int.ofNat_nonneg _
    have pf := toFlow hd load (sampleAll tm nn)
    exact ⟨x,⟨tm,pf⟩,obs,(exactCost d x tm pf q recq).symm.trans cost⟩

end
end TrainGraph
#print axioms TrainGraph.unpack
#print axioms TrainGraph.active
#print axioms TrainGraph.idle
#print axioms TrainGraph.tickSum
#print axioms TrainGraph.totalCount
#print axioms TrainGraph.increasing
#print axioms TrainGraph.unitDepart
#print axioms TrainGraph.shiftSum
#print axioms TrainGraph.schedule
#print axioms TrainGraph.movedUnique
#print axioms TrainGraph.movedValid
#print axioms TrainGraph.partitionWalk
#print axioms TrainGraph.ceilRule
#print axioms TrainGraph.incomingEq
#print axioms TrainGraph.restoreLoad
#print axioms TrainGraph.loadRules
#print axioms TrainGraph.canBoard
#print axioms TrainGraph.toFlow
#print axioms TrainGraph.initTick
#print axioms TrainGraph.changeTime
#print axioms TrainGraph.samples
#print axioms TrainGraph.sampleAll
#print axioms TrainGraph.bill
#print axioms TrainGraph.terminal
#print axioms TrainGraph.billing
#print axioms TrainGraph.exactCost
#print axioms TrainGraph.equivalent
