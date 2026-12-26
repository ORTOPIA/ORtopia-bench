import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p

namespace Priority
open scoped BigOperators
open WholeReference
def count {α : Type} [Fintype α] (f : α → Prop) :=
  (Finset.univ.filter f).card

theorem mono {α : Type} [Fintype α] {p q : α → Prop}
    (sub : ∀ x, p x → q x) : count p ≤ count q := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact sub x hx

theorem smaller {α : Type} [Fintype α] {p q : α → Prop}
    (sub : ∀ x, p x → q x) (a : α) (ha : q a) (na : ¬p a) : count p < count q := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact sub x hx
  · intro back
    exact na (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩))).2

theorem choose {α : Type} [Fintype α] (B E : α → Prop) (R : α → α → Prop)
    (lt : ∀ a b, R a b → ¬ R b a)
    (chain : ∀ a b c, R a b → R b c → R a c)
    (comp : ∀ a b, a ≠ b → R a b ∨ R b a)
    (cap : Nat) (room : count B ≤ cap) :
    (count B = min (count E) cap ∧ (∀ p, B p → E p) ∧
        ∀ p q, B p → E q → ¬B q → R p q) ↔
      (∀ p, B p ↔ E p ∧ count (fun q => E q ∧ R q p) < cap) := by
  let A := fun p q => E q ∧ R q p
  constructor
  · rintro ⟨h,sub,first⟩ p
    constructor
    · intro hp
      refine ⟨sub p hp, lt_of_lt_of_le (smaller (q := B) ?_ p hp ?_) room⟩
      · rintro q ⟨hq,hqp⟩
        by_contra nq
        exact lt q p hqp (first p q hp hq nq)
      · exact fun he => lt p p he.2 he.2
    · rintro ⟨hp,rank⟩
      by_contra nb
      have hs : count B < count E := smaller sub p hp nb
      have hc : cap ≤ count B := by omega
      have le : count B ≤ count (A p) := mono fun q hq => ⟨sub q hq,first q p hq hp nb⟩
      exact Nat.not_lt_of_le (le_trans hc le) rank
  · intro pick
    have sub : ∀ p, B p → E p := fun p hp => ((pick p).mp hp).1
    have less : ∀ p q, E p → R p q → count (A p) < count (A q) := by
      intro p q ep pq
      apply smaller _ p ⟨ep,pq⟩
      · exact fun h => lt p p h.2 h.2
      · exact fun a h => ⟨h.1,chain a p q h.2 pq⟩
    refine ⟨?_,sub,?_⟩
    · refine le_antisymm (le_min (mono sub) room) ?_
      by_cases h : ∃ p, E p ∧ ¬ B p
      · have hn : (Finset.univ.filter (fun i => E i ∧ ¬ B i)).Nonempty := by
          obtain ⟨p,hp⟩ := h
          exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ p,hp⟩⟩
        obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ (fun i => count (A i)) hn
        have hp' := (Finset.mem_filter.mp hp).2
        have hc : cap ≤ count (A p) := le_of_not_gt (fun r => hp'.2 ((pick p).mpr ⟨hp'.1,r⟩))
        apply le_trans (min_le_right _ _) (le_trans hc _)
        apply mono
        rintro q ⟨eq,qp⟩
        by_contra hq
        exact Nat.not_lt_of_le (hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ q,eq,hq⟩)) (less q p eq qp)
      · apply le_trans (min_le_left _ _)
        exact mono fun p ep => Classical.byContradiction fun nb => h ⟨p,ep,nb⟩
    · intro p q bp eq nq
      have pq : p ≠ q := by rintro rfl; exact nq bp
      rcases comp p q pq with hh | hh
      · exact hh
      · exact False.elim (nq ((pick q).mpr ⟨eq, lt_trans (less q p eq hh) ((pick p).mp bp).2⟩))
def phys (j : Visit) : Stop :=
  if h : j.val < 10 then ⟨j.val,h⟩ else ⟨19-j.val, by omega⟩
def directionVisit (a b : Stop) (v : Stop) : Visit :=
  if a < b then ⟨v.val, by omega⟩ else ⟨19-v.val, by omega⟩
def originVisit (d : Data) (p : Rider) := directionVisit (d.origin p) (d.destination p) (d.origin p)
def destVisit (d : Data) (p : Rider) := directionVisit (d.origin p) (d.destination p) (d.destination p)
def travel (d : Data) (j : Fin 19) : ℝ :=
  if h : j.val < 9 then d.road ⟨j.val,h⟩ else if h9 : j.val = 9 then d.turnTime else d.road ⟨18-j.val,by omega⟩
def board (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ originVisit d p = j
def eligible (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  originVisit d p = j ∧ d.riderArrival p ≤ x.departure i j ∧ i ≤ x.boardsOn p
def earlier (d : Data) (p q : Rider) : Prop :=
  (d.booked p = true ∧ d.booked q = false) ∨ (d.booked p = d.booked q ∧
    (d.riderArrival p < d.riderArrival q ∨ (d.riderArrival p = d.riderArrival q ∧ p < q)))
def countRiders (f : Rider → Prop) : Nat := by classical exact (Finset.univ.filter f).card
def bit (b : Bool) : Nat := if b then 1 else 0


theorem lexlt {α β : Type} [LinearOrder α] [LinearOrder β] (x y : α) (z t : β) :
    toLex (x,z) < toLex (y,t) ↔ x < y ∨ x = y ∧ z < t := by
  change Prod.Lex (· < ·) (· < ·) (x,z) (y,t) ↔ _
  constructor
  · intro h
    cases h with
    | left _ _ l => exact .inl l
    | right _ l => exact .inr ⟨rfl,l⟩
  · rintro (l | ⟨rfl,l⟩)
    · exact .left _ _ l
    · exact .right _ l
def key (d : Data) (p : Rider) := toLex (!d.booked p, toLex (d.riderArrival p, p))
theorem order (d : Data) (p q : Rider) : earlier d p q ↔ key d p < key d q := by
  unfold earlier key
  rw [lexlt, lexlt]
  cases ha : d.booked p <;> cases hb : d.booked q <;> simp
theorem priority (d : Data) (B E : Rider → Prop) (cap : Nat) (room : count B ≤ cap) :
    (count B = min (count E) cap ∧ (∀ p, B p → E p) ∧
        ∀ p q, B p → E q → ¬B q → earlier d p q) ↔
      (∀ p, B p ↔ E p ∧ count (fun q => E q ∧ earlier d q p) < cap) := by
  apply choose B E (earlier d) _ _ _ cap room
  · simpa only [order] using fun (a b : Rider) (ab : key d a < key d b) => lt_asymm ab
  · simpa only [order] using fun (a b c : Rider) (ab : key d a < key d b) (bc : key d b < key d c) => lt_trans ab bc
  · intro a b ne
    simp only [order]
    rcases lt_trichotomy (key d a) (key d b) with l|h|r
    · exact .inl l
    · exact False.elim (ne (congrArg (fun z => (ofLex (ofLex z).2).2) h))
    · exact .inr r

theorem atOrigin (d : Data) (p : Rider) :
    (if (d.origin p).val < (d.destination p).val then (d.origin p).val else 19-(d.origin p).val)
      = (originVisit d p).val := by
  unfold originVisit directionVisit
  by_cases h : d.origin p < d.destination p
  · rw [if_pos (Fin.lt_def.mp h), if_pos h]
  · rw [if_neg (mt Fin.lt_def.mpr h), if_neg h]
theorem atDest (d : Data) (p : Rider) :
    (if (d.origin p).val < (d.destination p).val then (d.destination p).val else 19-(d.destination p).val)
      = (destVisit d p).val := by
  unfold destVisit directionVisit
  by_cases h : d.origin p < d.destination p
  · rw [if_pos (Fin.lt_def.mp h), if_pos h]
  · rw [if_neg (mt Fin.lt_def.mpr h), if_neg h]
theorem asCount (f : Rider → Prop) [DecidablePred f] :
    (∑ p, if f p then (1:ℝ) else 0) = (count f:ℝ) := by
  rw [Finset.sum_boole]
  unfold count
  congr
theorem bound (a b : Nat) : (a:ℝ) < 30 - (b:ℝ) ↔ a < 30 - b := by
  rw [lt_sub_iff_add_lt,Nat.lt_sub_iff_add_lt]
  norm_cast
theorem capacity (a b : Nat) : (a:ℝ) + b ≤ 30 ↔ a + b ≤ 30 := by norm_cast
theorem total (a : Nat) : (20:ℝ) - a ≤ 8 ↔ 20 ≤ 8 + a := by
  rw [sub_le_iff_le_add]
  norm_cast
theorem unity (a : Nat) : (a:ℝ) ≤ 1 ↔ a ≤ 1 := by norm_cast
def stayed (d : Data) (x : Schedule) (i : Trip) (j : Visit) : Nat :=
  count (fun q => x.boardsOn q = i ∧ originVisit d q < j ∧ j < destVisit d q)
theorem countAt (d : Data) (x : Schedule) (i : Trip) (j : Visit) :
    count (board d x i j) = min (count (eligible d x i j)) (30-stayed d x i j) ∧
    stayed d x i j + count (board d x i j) ≤ 30 ∧
    (∀ p, board d x i j p → eligible d x i j p) ∧
    (∀ p q, board d x i j p → eligible d x i j q → ¬board d x i j q → earlier d p q) ↔
    (∀ p, board d x i j p ↔ eligible d x i j p ∧
      count (fun q => eligible d x i j q ∧ earlier d q p) < 30 - stayed d x i j) ∧
    stayed d x i j + count (board d x i j) ≤ 30 := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨(priority d (board d x i j) (eligible d x i j) (30 - stayed d x i j) (by omega)).mp ⟨a,h⟩,b⟩
  · rintro ⟨pick,b⟩
    obtain ⟨a,h⟩ := (priority d (board d x i j) (eligible d x i j) (30 - stayed d x i j)
      (by omega)).mpr pick
    exact ⟨a,b,h⟩
theorem orient (d : Data) (p q : Rider) :
    (d.booked p = true ∧ ¬d.booked q = true ∨ d.booked q = d.booked p ∧
    (d.riderArrival p < d.riderArrival q ∨ (d.riderArrival p = d.riderArrival q ∧ p.val < q.val)))
    ↔ earlier d p q := by
  unfold earlier
  rw [Bool.not_eq_true,eq_comm (a := d.booked q) (b := d.booked p)]
  rfl

open scoped BigOperators

theorem physSum (d : Data) (j : Visit) :
    (∑ b : Stop, if b.val = j.val ∨ b.val + j.val = 19 then d.baseDwell b else 0) =
      d.baseDwell (phys j) := by
  have selectStop (b : Stop) :
      (b.val = j.val ∨ b.val + j.val = 19) ↔ b = phys j := by
    unfold phys
    split <;> simp only [Fin.ext_iff] <;> omega
  simp only [selectStop]
  simp

theorem travelSum (d : Data) (j : Fin 19) :
    (if j.castSucc.val = 9 then d.turnTime else
      ∑ r : Fin 9, if r.val = j.castSucc.val ∨ r.val + j.castSucc.val = 18 then d.road r else 0)
      = travel d j := by
  simp only [Fin.coe_castSucc, travel]
  by_cases h : j.val < 9
  · have selectOut (r : Fin 9) :
        (r.val = j.val ∨ r.val + j.val = 18) ↔ r = ⟨j.val,h⟩ := by simp only [Fin.ext_iff]; omega
    simp only [if_neg (show j.val ≠ 9 by omega), dif_pos h, selectOut]
    simp
  rw [dif_neg h]
  by_cases t : j.val = 9
  · rw [if_pos t, dif_pos t]
  · have selectBack (r : Fin 9) :
        (r.val = j.val ∨ r.val + j.val = 18) ↔ r = ⟨18-j.val,by omega⟩ := by simp only [Fin.ext_iff]; omega
    simp only [if_neg t, dif_neg t, selectBack]
    simp

theorem nextPair (P : Fin 20 → Fin 20 → Prop) :
    (∀ i k : Fin 20, k.val = i.val+1 → P i k) ↔ ∀ i : Fin 19, P i.castSucc i.succ := by
  constructor
  · exact fun h i => h _ _ rfl
  · intro h i k hsucc
    let t : Fin 19 := ⟨i.val,by omega⟩
    have hi : t.castSucc = i := Fin.ext rfl
    have hk : t.succ = k := Fin.ext hsucc.symm
    rw [← hi, ← hk]
    exact h t

theorem motion (d : Data) (x : Schedule) :
    (∀ (i : Trip) (j l : Visit), l.val = j.val + 1 → x.arrival i l = x.departure i j +
      (if j.val = 9 then d.turnTime else
        ∑ r : Fin 9, if r.val = j.val ∨ r.val + j.val = 18 then d.road r else 0)) ↔
    (∀ i (j : Fin 19), x.arrival i j.succ = x.departure i j.castSucc + travel d j) := by
  simp only [nextPair, travelSum]

theorem headway (x : Schedule) :
    (∀ (i k : Trip) (j : Visit), k.val = i.val + 1 → x.arrival k j - x.departure i j ≥ 6) ↔
    (∀ (i : Fin 19) j, 6 ≤ x.arrival i.succ j - x.departure i.castSucc j) := by
  constructor
  · exact fun h i j => h i.castSucc i.succ j rfl
  · intro h i k j
    exact (nextPair (fun a b => 6 ≤ x.arrival b j - x.departure a j)).mpr (fun t => h t j) i k

theorem bitReal (b : Bool) : (if b = true then (1 : ℝ) else 0) = (bit b : ℝ) := by
  cases b <;> simp [bit]

theorem bitSum (f : Trip → Bool) :
    (∑ k, if f k = true then (1 : ℝ) else 0) = ((∑ k, bit (f k) : ℕ) : ℝ) := by
  simp only [bitReal, Nat.cast_sum]

theorem bitSum₂ (f : Trip → Trip → Bool) :
    (∑ i, ∑ k, if f i k = true then (1 : ℝ) else 0) =
      ((∑ i, ∑ k, bit (f i k) : ℕ) : ℝ) := by
  simp only [bitReal, Nat.cast_sum]

theorem bitLimit (f : Trip → Bool) :
    (∑ k, if f k = true then (1 : ℝ) else 0) ≤ 1 ↔ (∑ k, bit (f k)) ≤ 1 := by
  rw [bitSum]
  exact_mod_cast Iff.rfl

theorem fleetBound (f : Trip → Trip → Bool) :
    (20:ℝ) - (∑ i, ∑ k, if f i k = true then (1 : ℝ) else 0) ≤ 8 ↔
    20 ≤ 8 + (∑ i, ∑ k, bit (f i k)) := by
  rw [bitSum₂, sub_le_iff_le_add]
  exact_mod_cast Iff.rfl

private theorem pickupCode (d : Data) (p : Rider) (j : Visit) :
    ((if (d.origin p).val < (d.destination p).val then (d.origin p).val
      else 19 - (d.origin p).val) = j.val) ↔ originVisit d p = j := by
  unfold originVisit directionVisit
  by_cases h : d.origin p < d.destination p
  · have hv : (d.origin p).val < (d.destination p).val := h
    simp only [if_pos h, if_pos hv, Fin.ext_iff]
  · have hv : ¬(d.origin p).val < (d.destination p).val := h
    simp only [if_neg h, if_neg hv, Fin.ext_iff]

private theorem reorderWait (f : Trip → Visit → Rider → ℝ) :
    (∑ i, ∑ j, ∑ p, f i j p) = ∑ p, ∑ i, ∑ j, f i j p := by
  rw [Finset.sum_comm (f := fun p i => ∑ j, f i j p)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

private theorem selectWait (a : Trip) (b : Visit) (f : Trip → Visit → ℝ) :
    (∑ i, ∑ j, if a = i ∧ b = j then f i j else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem waitSum (d : Data) (x : Schedule) :
    (∑ i : Trip, ∑ j : Visit, ∑ p : Rider, if x.boardsOn p = i ∧
       (if (d.origin p).val < (d.destination p).val then (d.origin p).val
        else 19 - (d.origin p).val) = j.val then x.departure i j - d.riderArrival p else 0) =
    ∑ p, (x.departure (x.boardsOn p) (originVisit d p) - d.riderArrival p) := by
  simp only [pickupCode]
  rw [reorderWait]
  apply Finset.sum_congr rfl
  intro p _
  exact selectWait (x.boardsOn p) (originVisit d p) (fun i j => x.departure i j - d.riderArrival p)

theorem nextTime (f : Trip → Trip → ℝ) :
    (∑ i : Trip, ∑ k : Trip, if k.val = i.val+1 then f i k else 0) =
      ∑ i : Fin 19, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have lastOff : (∑ k : Trip, if k.val = (Fin.last 19).val+1 then f (Fin.last 19) k else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (show k.val ≠ 19+1 by omega)
  rw [lastOff, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i.succ]
  · exact if_pos rfl
  · intro k _ h
    exact if_neg (fun he => h (Fin.ext he))
  · simp

theorem cost (d : Data) (x : Schedule) :
    (gold ()).value d x =
    (∑ i : Trip, ∑ j : Visit, ∑ p : Rider, if x.boardsOn p = i ∧
       (if (d.origin p).val < (d.destination p).val then (d.origin p).val
        else 19 - (d.origin p).val) = j.val then x.departure i j - d.riderArrival p else 0) / 2820 +
    (3 * (∑ i : Trip, ∑ k : Trip, if k.val = i.val+1 then
      |x.departure k 0 - x.departure i 0 - 6| else 0)) / 1140 -
    (∑ i, ∑ k, if x.successor i k = true then (1:ℝ) else 0) / 95 := by
  rw [waitSum, nextTime]
  simp only [bitReal]
  change
    (1/2 : ℝ) * (∑ p, (x.departure (x.boardsOn p) (originVisit d p) - d.riderArrival p)) / 1410 +
    (3/10 : ℝ) * (∑ i : Fin 19, |x.departure i.succ 0 - x.departure i.castSucc 0 - 6|) / 114 -
    (1/5 : ℝ) * (∑ i, ∑ k, ((bit (x.successor i k) : Nat) : ℝ)) / 19 = _
  ring

theorem feasible (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted, motion, headway, physSum, bitLimit, fleetBound]
  simp only [atOrigin, atDest, orient, ge_iff_le, gt_iff_lt, asCount, bound, capacity, ← Fin.ext_iff]
  constructor
  · rintro ⟨visit,starts,move,sep,follow,lim,size⟩
    have common := fun i j => (countAt d x i j).mp
      ⟨(visit i j).1,(visit i j).2.1,(visit i j).2.2.1,(visit i j).2.2.2.1⟩
    refine ⟨?_,?_,?_,move,?_,starts,sep,?_,size,?_⟩
    · exact fun i j => (common i j).1
    · exact fun i j => (common i j).2
    · exact fun i j => ⟨(visit i j).2.2.2.2.1,(visit i j).2.2.2.2.2.1⟩
    · exact fun i j => (visit i j).2.2.2.2.2.2
    · exact fun i => ⟨(lim i).2, (lim i).1, fun k hk => (follow i k hk).1⟩
    · exact fun i k hk => (follow i k hk).2
  · rintro ⟨pick,load,dwell,move,bd,starts,sep,lim,size,follow⟩
    refine ⟨?_,starts,move,sep,?_,fun i => ⟨(lim i).2.1,(lim i).1⟩,size⟩
    · intro i j
      obtain ⟨a,b,c,e⟩ := (countAt d x i j).mpr ⟨pick i j,load i j⟩
      exact ⟨a,b,c,e,(dwell i j).1,(dwell i j).2,bd i j⟩
    · exact fun i k h => ⟨(lim i).2.2 k h,follow i k h⟩

end Priority

open scoped BigOperators
namespace GraphSteps

theorem accumulate {α : Type} [AddCommMonoid α] (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, x (t+1) = x t + inc t) ↔
    ∀ t, x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t
    induction t with
    | zero => simpa using start
    | succ t ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0
    · intro t
      rw [h (t+1), h t, Finset.sum_range_succ, add_assoc]

theorem upto {α : Type} [AddCommMonoid α] (n : ℕ) (x inc : ℕ → α) (init : α) :
    (x 0 = init ∧ ∀ t, t < n → x (t+1) = x t + inc t) ↔
    ∀ t, t ≤ n → x t = init + ∑ j ∈ Finset.range t, inc j := by
  constructor
  · rintro ⟨start, step⟩ t ht
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [step t ht, ih (Nat.le_of_succ_le ht), Finset.sum_range_succ, add_assoc]
  · intro h
    constructor
    · simpa using h 0 (Nat.zero_le _)
    · intro t ht
      rw [h (t+1) ht, h t (Nat.le_of_lt ht), Finset.sum_range_succ, add_assoc]

theorem leftSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldl (· + ·) z = z + l.sum := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem rightSum {α : Type} [AddMonoid α] (l : List α) (z : α) :
    l.foldr (· + ·) z = l.sum + z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

end GraphSteps


def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 50000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (bad : ∀ q : GParam, (gold q).sense ≠ (submitted q).sense) (p : GParam) =>
      bad p ((h p).1)) ?_ ?_
    · intro q hc
      solve | cases hc
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(Priority.feasible p d x).mp h,rfl,(Priority.cost d x).symm⟩
    · exact fun d _ x h => ⟨x,(Priority.feasible p d x).mpr h,rfl,Priority.cost d x⟩
  | ortopia_try 1500000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
    · intro d hd x hx
      first
      | ortopia_try 250000 => (refine ⟨x, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.1, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨x.2, ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, 0), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, ()), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, false), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
      | ortopia_try 250000 => (refine ⟨(x, default), ?_, ?_, ?_⟩ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx | exact ⟨hx, rfl⟩ | exact ⟨rfl, hx⟩ | ortopia_try 25000 => (have facts := And.intro hx hd; ortopia_from facts) | ortopia_try 40000 => (simpa only [gold, submitted, WholeReference.model] using hx) | ortopia_try 50000 => (simp only [gold, submitted, WholeReference.model, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] <;> first | rfl | ac_rfl) | ortopia_try 80000 => (simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, zero_add, add_zero, one_mul, mul_one] at hx ⊢ <;> (first | assumption | rfl | exact hx.1 | exact hx.2 | ortopia_from hx)) | ortopia_try 12000 => (simpa only [gold, submitted, WholeReference.model, and_assoc, and_left_comm, and_comm] using hx)))
  | ortopia_try 120000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    · intro d hd y v
      solve
      | rfl
      | ortopia_try 80000 => (simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, exists_prop, exists_and_left])
      | simp only [gold, submitted, WholeReference.model] at hd
        simp [PlanGraph.Reachable, gold, submitted, WholeReference.model, hd]
  | ortopia_try 660000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
    · intro d hd x hx
      refine ⟨x, ?_, ?_, ?_⟩
      all_goals
        solve
        | rfl
        | assumption
        | ortopia_try 140000 =>
          simp only [gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] at hx ⊢
          all_goals first | rfl | assumption | ortopia_from hx | ac_rfl | ring
        | ortopia_try 90000 =>
          simp only [gold, submitted, WholeReference.model, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_comm, Finset.sum_range_succ] at hx hd ⊢
          all_goals
            have facts := And.intro hx hd
            first | ortopia_from facts | rfl | ring | linarith
  | ortopia_try 180000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine ⟨rfl, ?_⟩
    intro d hd plan value
    simp only [PlanGraph.Reachable, gold, submitted, WholeReference.model, GraphSteps.accumulate, GraphSteps.upto, GraphSteps.leftSum, GraphSteps.rightSum, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right]
    all_goals
      first
      | rfl
      | (constructor <;> intro h <;> ortopia_from h)
      | (simp only [Classical.skolem, Prod.exists, and_assoc, and_true, true_and, and_self, forall_and, Prod.mk.injEq, exists_prop, exists_and_left, exists_and_right, exists_eq_left, exists_eq_right, Finset.sum_filter, Fintype.sum_ite_eq, Fintype.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, mul_ite, ite_mul, Bool.and_eq_true, ite_not, ite_and, ite_true, ite_false, ite_self, one_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero, abs_le, Real.sqrt_le_iff, Fin.val_last, Fin.val_succ, sub_le_iff_le_add, le_sub_iff_add_le, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] <;>
          first | rfl | (constructor <;> intro h <;> ortopia_from h))
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (gold p).Raw d)
      (hi : (gold p).accepts d) (hx : (gold p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (submitted p) d ((gold p).observe d x) ((gold p).value d x)) =>
      PlanGraph.refOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | ortopia_try 250000 =>
    apply Pilot.Finding.different
    intro h
    refine (fun (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
      (hi : (gold p).accepts d) (hx : (submitted p).feasible d x)
      (hn : ¬ PlanGraph.Reachable (gold p) d ((submitted p).observe d x) ((submitted p).value d x)) =>
      PlanGraph.candOnly (a := gold p) (b := submitted p) d x hi hx hn (h p)) ?_ ?_ ?_ ?_ ?_ ?_
    · first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 1 | exact default | rfl | decide) | (constructor <;> (first | exact 1 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · try dsimp only [gold, submitted, WholeReference.model]
      first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default | (intros; solve | exact 0 | exact default | rfl | decide) | (constructor <;> (first | exact 0 | exact () | exact false | exact Int | exact Pilot.integers | infer_instance | exact default))))
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · solve | trivial | simp [gold, submitted, WholeReference.model] | decide
    · rintro ⟨y, hy, hplan, hv⟩
      dsimp only [gold, submitted, WholeReference.model] at hplan hv
      try subst y
      solve | contradiction | simp [gold, submitted, WholeReference.model] at hv hy
  | exact .unknown
end
#print axioms finding
#reduce finding.status

theorem wholeVerified : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := finding.proved rfl
#print axioms wholeVerified

#check wholeVerified

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := wholeVerified
#print axioms R13exact
#check R13exact
#check finding
#check wholeVerified
