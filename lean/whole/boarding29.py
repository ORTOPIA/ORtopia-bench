"""Supplemental Lean proofs of the public plan-and-value obligations.

The goal contains the actual submission and the pinned reference. Nothing
here can certify a result without type checking both and replaying the proof.
"""
from whole.boarding_values29 import HELPERS as _VALUES

_P0110 = (r"""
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
""" + _VALUES + r"""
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
""", r"""  | ortopia_try 2800000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(Priority.feasible p d x).mp h,rfl,(Priority.cost d x).symm⟩
    · exact fun d _ x h => ⟨x,(Priority.feasible p d x).mpr h,rfl,Priority.cost d x⟩
""")

_PROOFS = {
    "P0110": _P0110,
}


def alternatives(pid):
    helpers, tactic = _PROOFS.get(pid, ("", ""))
    return (), helpers, tactic

