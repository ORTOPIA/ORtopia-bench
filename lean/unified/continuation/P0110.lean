import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Ring

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false

namespace P0110

open WholeReference
open scoped BigOperators
noncomputable section

def pool (f : Rider → Prop) : Finset Rider := by
  classical
  exact Finset.univ.filter f

def pop (f : Rider → Prop) : ℕ := (pool f).card

theorem memPool (f : Rider → Prop) (p : Rider) :
    p ∈ pool f ↔ f p := by
  classical
  unfold pool
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem popMono {f g : Rider → Prop} (h : ∀ p, f p → g p) :
    pop f ≤ pop g := by
  unfold pop
  apply Finset.card_le_card
  intro p hp
  exact (memPool g p).mpr (h p ((memPool f p).mp hp))

theorem popStrict {f g : Rider → Prop} (h : ∀ p, f p → g p)
    (p : Rider) (hg : g p) (hf : ¬ f p) :
    pop f < pop g := by
  unfold pop
  apply Finset.card_lt_card
  constructor
  · intro q hq
    exact (memPool g q).mpr (h q ((memPool f q).mp hq))
  · intro hs
    exact hf ((memPool f p).mp (hs ((memPool g p).mpr hg)))

theorem popUnion (f g : Rider → Prop) (h : ∀ p, f p → g p → False) :
    pop (fun p => f p ∨ g p) = pop f + pop g := by
  have he : pool (fun p => f p ∨ g p) = pool f ∪ pool g := by
    apply Finset.ext
    intro p
    simp only [memPool, Finset.mem_union]
  unfold pop
  rw [he]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact h p ((memPool f p).mp hp) ((memPool g p).mp hq)

def station (j : Visit) : Stop :=
  if h : j.val < 10 then ⟨j.val, h⟩ else ⟨19 - j.val, by omega⟩

def directed (a b v : Stop) : Visit :=
  if a < b then ⟨v.val, by omega⟩ else ⟨19 - v.val, by omega⟩

def startV (d : Data) (p : Rider) :=
  directed (d.origin p) (d.destination p) (d.origin p)

def endV (d : Data) (p : Rider) :=
  directed (d.origin p) (d.destination p) (d.destination p)

def enters (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ startV d p = j

def waits (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  startV d p = j ∧ d.riderArrival p ≤ x.departure i j ∧ i ≤ x.boardsOn p

def stays (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ startV d p < j ∧ j < endV d p

def leaves (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ endV d p = j

def precedes (d : Data) (p q : Rider) : Prop :=
  (d.booked p = true ∧ d.booked q = false) ∨
  (d.booked p = d.booked q ∧
    (d.riderArrival p < d.riderArrival q ∨
      (d.riderArrival p = d.riderArrival q ∧ p < q)))

def flag (b : Bool) : ℕ := if b then 1 else 0

theorem preIrrefl (d : Data) (p : Rider) : ¬ precedes d p p := by
  rintro (⟨ha, hb⟩ | ⟨_, h⟩)
  · have he : true = false := ha.symm.trans hb
    cases he
  · rcases h with hlt | ⟨_, hlt⟩
    · exact (lt_irrefl _) hlt
    · exact (lt_irrefl _) hlt

theorem preTrans (d : Data) (p q r : Rider) :
    precedes d p q → precedes d q r → precedes d p r := by
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) (⟨hc, hd⟩ | ⟨hc, hd⟩)
  · exact Or.inl ⟨ha, hd⟩
  · exact Or.inl ⟨ha, hc.symm.trans hb⟩
  · exact Or.inl ⟨ha.trans hc, hd⟩
  · refine Or.inr ⟨ha.trans hc, ?_⟩
    rcases hb with hb | ⟨hb, h₁⟩
    · rcases hd with hd | ⟨hd, h₂⟩
      · exact Or.inl (lt_trans hb hd)
      · exact Or.inl (lt_of_lt_of_le hb (le_of_eq hd))
    · rcases hd with hd | ⟨hd, h₂⟩
      · exact Or.inl (lt_of_le_of_lt (le_of_eq hb) hd)
      · exact Or.inr ⟨hb.trans hd, lt_trans h₁ h₂⟩

theorem boolOpposite (a b : Bool) (h : a ≠ b) :
    (a = true ∧ b = false) ∨ (b = true ∧ a = false) := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact (h rfl).elim

theorem preTotal (d : Data) (p q : Rider) (hne : p ≠ q) :
    precedes d p q ∨ precedes d q p := by
  by_cases hb : d.booked p = d.booked q
  · rcases lt_trichotomy (d.riderArrival p) (d.riderArrival q) with h | h | h
    · exact Or.inl (Or.inr ⟨hb, Or.inl h⟩)
    · rcases lt_or_gt_of_ne hne with hp | hp
      · exact Or.inl (Or.inr ⟨hb, Or.inr ⟨h, hp⟩⟩)
      · exact Or.inr (Or.inr ⟨hb.symm, Or.inr ⟨h.symm, hp⟩⟩)
    · exact Or.inr (Or.inr ⟨hb.symm, Or.inl h⟩)
  · rcases boolOpposite _ _ hb with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem lastMember (R : Rider → Rider → Prop)
    (tr : ∀ a b c, R a b → R b c → R a c)
    (tot : ∀ a b, a ≠ b → R a b ∨ R b a)
    (s : Finset Rider) :
    s.Nonempty → ∃ p ∈ s, ∀ q ∈ s, q ≠ p → R q p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rintro ⟨p, hp⟩
    simp at hp
  | @insert a s ha ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨b, hb, hm⟩ := ih hs
      have hab : a ≠ b := by
        intro e
        apply ha
        rw [e]
        exact hb
      rcases tot a b hab with h | h
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro q hq hn
        rcases Finset.mem_insert.mp hq with he | he
        · subst q
          exact h
        · exact hm q he hn
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro q hq hn
        rcases Finset.mem_insert.mp hq with he | he
        · exact (hn he).elim
        · by_cases hqb : q = b
          · subst q
            exact h
          · exact tr q b a (hm q he hqb) h
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro q hq hn
      rcases Finset.mem_insert.mp hq with he | he
      · exact (hn he).elim
      · exact (hs ⟨q, he⟩).elim

-- The rank cutoff selects exactly the required number of eligible riders in priority order.
theorem selectionIff (d : Data) (B E : Rider → Prop) (n : ℕ)
    (hn : n ≤ pop E) :
    (pop B = n ∧ (∀ p, B p → E p) ∧
      (∀ p q, B p → E q → ¬ B q → precedes d p q)) ↔
    (∀ p, B p ↔ E p ∧ pop (fun q => E q ∧ precedes d q p) < n) := by
  classical
  constructor
  · rintro ⟨hc, he, ho⟩ p
    constructor
    · intro hp
      refine ⟨he p hp, ?_⟩
      rw [← hc]
      refine popStrict ?_ p hp ?_
      · intro q hq
        by_contra hnb
        exact preIrrefl d p
          (preTrans d p q p (ho p q hp hq.1 hnb) hq.2)
      · intro h
        exact preIrrefl d p h.2
    · rintro ⟨hp, hr⟩
      by_contra hnb
      have hle : pop B ≤ pop (fun q => E q ∧ precedes d q p) := by
        apply popMono
        intro q hq
        exact ⟨he q hq, ho q p hq hp hnb⟩
      exact (not_lt_of_ge (hc ▸ hle)) hr
  · intro h
    have he : ∀ p, B p → E p := fun p hp => ((h p).mp hp).1
    have ho : ∀ p q, B p → E q → ¬ B q → precedes d p q := by
      intro p q hp hq hnb
      have hne : p ≠ q := by
        intro e
        subst q
        exact hnb hp
      rcases preTotal d p q hne with hpr | hpr
      · exact hpr
      · have hle : pop (fun r => E r ∧ precedes d r q) ≤
            pop (fun r => E r ∧ precedes d r p) := by
          apply popMono
          intro r hr
          exact ⟨hr.1, preTrans d r q p hr.2 hpr⟩
        exact (hnb ((h q).mpr ⟨hq,
          lt_of_le_of_lt hle ((h p).mp hp).2⟩)).elim
    refine ⟨le_antisymm ?_ ?_, he, ho⟩
    · by_cases hb : (pool B).Nonempty
      · obtain ⟨p, hp, hm⟩ :=
          lastMember (precedes d) (preTrans d) (preTotal d) (pool B) hb
        have bp := (memPool B p).mp hp
        let A : Rider → Prop := fun q => E q ∧ precedes d q p
        have ha : p ∉ pool A := by
          intro hpa
          exact preIrrefl d p ((memPool A p).mp hpa).2
        have hs : pool B ⊆ insert p (pool A) := by
          intro q hq
          apply Finset.mem_insert.mpr
          by_cases hqp : q = p
          · exact Or.inl hqp
          · exact Or.inr ((memPool A q).mpr
              ⟨he q ((memPool B q).mp hq), hm q hq hqp⟩)
        have hcard := Finset.card_le_card hs
        rw [Finset.card_insert_of_not_mem ha] at hcard
        exact le_trans hcard (Nat.succ_le_of_lt ((h p).mp bp).2)
      · have hz : pool B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hb
        unfold pop
        rw [hz, Finset.card_empty]
        exact Nat.zero_le _
    · by_contra hsmall
      let U : Rider → Prop := fun p => E p ∧ ¬ B p
      have hu : (pool U).Nonempty := by
        by_contra hnone
        apply hsmall
        refine le_trans hn (popMono ?_)
        intro p hp
        by_contra hnb
        exact hnone ⟨p, (memPool U p).mpr ⟨hp, hnb⟩⟩
      obtain ⟨p, hp, hm⟩ := lastMember
        (fun a b => precedes d b a)
        (fun a b c hab hbc => preTrans d c b a hbc hab)
        (fun a b hab => preTotal d b a (Ne.symm hab))
        (pool U) hu
      have hup := (memPool U p).mp hp
      have hle : pop (fun q => E q ∧ precedes d q p) ≤ pop B := by
        apply popMono
        intro q hq
        by_contra hnb
        have hqp : q ≠ p := by
          intro e
          subst q
          exact preIrrefl d p hq.2
        have hmem := (memPool U q).mpr ⟨hq.1, hnb⟩
        exact preIrrefl d p (preTrans d p q p (hm q hmem hqp) hq.2)
      exact hup.2 ((h p).mpr ⟨hup.1,
        lt_of_le_of_lt hle (lt_of_not_ge hsmall)⟩)

def refVisit (d : Data) (x : Schedule) (i : Trip) (j : Visit) : Prop :=
  let s := pop (stays d x i j)
  let b := pop (enters d x i j)
  let a := pop (leaves d x i j)
  b = min (pop (waits d x i j)) (30 - s) ∧
  s + b ≤ 30 ∧
  (∀ p, enters d x i j p → waits d x i j p) ∧
  (∀ p q, enters d x i j p → waits d x i j q →
    ¬ enters d x i j q → precedes d p q) ∧
  x.dwell i j = d.baseDwell (station j) +
    max (d.boardingTime * b) (d.alightingTime * a) ∧
  x.departure i j = x.arrival i j + x.dwell i j ∧
  0 ≤ 360 + x.arrival i j

def refFleet (x : Schedule) : Prop :=
  (∀ i k, x.successor i k = true →
    i < k ∧ 3 ≤ x.departure k 0 - x.arrival i 19 ∧
    x.departure k 0 - x.arrival i 19 ≤ 8 ∧
    x.departure i 19 ≤ x.departure k 0) ∧
  (∀ i, (∑ k, flag (x.successor i k)) ≤ 1 ∧
    (∑ k, flag (x.successor k i)) ≤ 1) ∧
  20 ≤ 8 + (∑ i, ∑ k, flag (x.successor i k))

def refFits (d : Data) (x : Schedule) : Prop :=
  (∀ i j, refVisit d x i j) ∧
  (∀ i, (∃ z : Int, x.departure i 0 = z) ∧ x.departure i 19 ≤ 840) ∧
  (∀ i (j : Fin 19), x.arrival i j.succ =
    x.departure i j.castSucc + d.travelTime j) ∧
  (∀ (i : Fin 19) j, 6 ≤ x.arrival i.succ j - x.departure i.castSucc j) ∧
  refFleet x

def refValue (d : Data) (x : Schedule) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ p, (x.departure (x.boardsOn p) (startV d p) - d.riderArrival p)) / 1410 +
  (3 / 10 : ℝ) *
    (∑ i : Fin 19, |x.departure i.succ 0 - x.departure i.castSucc 0 - 6|) / 114 -
  (1 / 5 : ℝ) *
    (∑ i, ∑ k, ((flag (x.successor i k) : ℕ) : ℝ)) / 19

open Classical
attribute [local instance] Classical.propDecidable

def coord (a b v : Stop) : ℕ :=
  if a.val < b.val then v.val else 19 - v.val

def startN (d : Data) (p : Rider) : ℕ :=
  coord (d.origin p) (d.destination p) (d.origin p)

def endN (d : Data) (p : Rider) : ℕ :=
  coord (d.origin p) (d.destination p) (d.destination p)

theorem coordVal (a b v : Stop) :
    coord a b v = (directed a b v).val := by
  unfold coord directed
  by_cases h : a < b
  · have hv : a.val < b.val := h
    rw [if_pos hv, if_pos h]
  · have hv : ¬ a.val < b.val := h
    rw [if_neg hv, if_neg h]

theorem startVal (d : Data) (p : Rider) :
    startN d p = (startV d p).val :=
  coordVal _ _ _

theorem endVal (d : Data) (p : Rider) :
    endN d p = (endV d p).val :=
  coordVal _ _ _

theorem increasing (d : Data) (hd : ∀ p, d.origin p ≠ d.destination p)
    (p : Rider) : startN d p < endN d p := by
  have hn : (d.origin p).val ≠ (d.destination p).val :=
    fun e => hd p (Fin.ext e)
  have ha : (d.origin p).val < 10 := (d.origin p).isLt
  have hb : (d.destination p).val < 10 := (d.destination p).isLt
  unfold startN endN coord
  by_cases h : (d.origin p).val < (d.destination p).val
  · simp only [if_pos h]
    exact h
  · simp only [if_neg h]
    omega

theorem startIff (d : Data) (p : Rider) (j : Visit) :
    startN d p = j.val ↔ startV d p = j := by
  rw [startVal]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem endIff (d : Data) (p : Rider) (j : Visit) :
    endN d p = j.val ↔ endV d p = j := by
  rw [endVal]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

abbrev gets (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ startN d p = j.val

abbrev ready (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  startN d p = j.val ∧ d.riderArrival p ≤ x.departure i j ∧ i ≤ x.boardsOn p

abbrev aboard (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ startN d p < j.val ∧ j.val ≤ endN d p

abbrev exitsN (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  aboard d x i j p ∧ endN d p = j.val

abbrev remains (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  aboard d x i j p ∧ ¬ exitsN d x i j p

abbrev priorityN (d : Data) (p q : Rider) : Prop :=
  (d.booked p = true ∧ d.booked q = false) ∨
  (d.booked p = d.booked q ∧ d.riderArrival p < d.riderArrival q) ∨
  (d.booked p = d.booked q ∧ d.riderArrival p = d.riderArrival q ∧ p < q)

theorem getsEq (d : Data) (x : Schedule) (i : Trip) (j : Visit) :
    gets d x i j = enters d x i j := by
  funext p
  apply propext
  exact and_congr Iff.rfl (startIff d p j)

theorem readyEq (d : Data) (x : Schedule) (i : Trip) (j : Visit) :
    ready d x i j = waits d x i j := by
  funext p
  apply propext
  exact and_congr (startIff d p j) Iff.rfl

theorem remainsEq (d : Data) (x : Schedule) (i : Trip) (j : Visit) :
    remains d x i j = stays d x i j := by
  funext p
  apply propext
  constructor
  · rintro ⟨h, hn⟩
    have hlt : j.val < endN d p :=
      lt_of_le_of_ne h.2.2 (fun e => hn ⟨h, e.symm⟩)
    have hs := h.2.1
    rw [startVal] at hs
    rw [endVal] at hlt
    exact ⟨h.1, hs, hlt⟩
  · rintro ⟨hi, hs, ht⟩
    have hs' : startN d p < j.val := by
      rw [startVal]
      exact hs
    have ht' : j.val < endN d p := by
      rw [endVal]
      exact ht
    exact ⟨⟨hi, hs', le_of_lt ht'⟩,
      fun h => (ne_of_lt ht') h.2.symm⟩

theorem exitsEq (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) (i : Trip) (j : Visit) :
    exitsN d x i j = leaves d x i j := by
  funext p
  apply propext
  constructor
  · intro h
    exact ⟨h.1.1, (endIff d p j).mp h.2⟩
  · rintro ⟨hi, he⟩
    have hv := (endIff d p j).mpr he
    have hs := increasing d hd p
    rw [hv] at hs
    exact ⟨⟨hi, hs, le_of_eq hv.symm⟩, hv⟩

theorem priorityEq (d : Data) : priorityN d = precedes d := by
  funext p q
  apply propext
  constructor
  · rintro (h | ⟨ha, hb⟩ | ⟨ha, hb, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, Or.inl hb⟩
    · exact Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩
  · rintro (h | ⟨ha, hb⟩)
    · exact Or.inl h
    · rcases hb with hb | hb
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr ⟨ha, hb⟩)

def tally (f : Rider → Prop) [DecidablePred f] : ℕ :=
  ∑ p, if f p then (1 : ℕ) else 0

theorem tallyEq (f : Rider → Prop) [DecidablePred f] :
    tally f = pop f := by
  have he : Finset.univ.filter f = pool f := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, memPool]
    exact and_iff_right (Finset.mem_univ p)
  unfold tally pop
  rw [← Finset.sum_filter, he]
  simp

def baseN (d : Data) (j : Visit) : ℝ :=
  ∑ v : Stop, if v.val = min j.val (19 - j.val) then d.baseDwell v else 0

theorem baseEq (d : Data) (j : Visit) :
    baseN d j = d.baseDwell (station j) := by
  have he : min j.val (19 - j.val) = (station j).val := by
    unfold station
    by_cases h : j.val < 10
    · rw [dif_pos h]
      exact min_eq_left (by omega)
    · rw [dif_neg h]
      exact min_eq_right (by omega)
  unfold baseN
  rw [he, Finset.sum_eq_single (station j)]
  · exact if_pos rfl
  · intro v _ hv
    exact if_neg (fun e => hv (Fin.ext e))
  · intro h
    exact (h (Finset.mem_univ _)).elim

def rankRule (d : Data) (x : Schedule) (i : Trip) (j : Visit) : Prop :=
  ∀ p, gets d x i j p ↔
    ready d x i j p ∧
    tally (fun q => ready d x i j q ∧ priorityN d q p) <
      min (tally (ready d x i j)) (30 - tally (remains d x i j))

def dwellRule (d : Data) (x : Schedule) (i : Trip) (j : Visit) : Prop :=
  x.dwell i j = baseN d j +
    max (d.boardingTime * (tally (gets d x i j) : ℝ))
      (d.alightingTime * (tally (exitsN d x i j) : ℝ))

def capacityRule (d : Data) (x : Schedule) (i : Trip) (j : Visit) : Prop :=
  tally (fun p => remains d x i j p ∨ gets d x i j p) ≤ 30

theorem visitIff (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) (i : Trip) (j : Visit) :
    refVisit d x i j ↔
      rankRule d x i j ∧ dwellRule d x i j ∧
      x.departure i j = x.arrival i j + x.dwell i j ∧
      0 ≤ 360 + x.arrival i j ∧ capacityRule d x i j := by
  have hdis : ∀ p, stays d x i j p → enters d x i j p → False := by
    intro p hs hb
    exact (ne_of_lt hs.2.1) hb.2
  have hcount := popUnion (stays d x i j) (enters d x i j) hdis
  have hsel := selectionIff d (enters d x i j) (waits d x i j)
    (min (pop (waits d x i j)) (30 - pop (stays d x i j)))
    (min_le_left _ _)
  unfold refVisit rankRule dwellRule capacityRule
  simp only [tallyEq]
  rw [getsEq d x i j, readyEq d x i j, priorityEq d,
    remainsEq d x i j, exitsEq d x hd i j, baseEq d j, hcount]
  constructor
  · rintro ⟨hc, hcap, he, ho, hw, hp, ht⟩
    exact ⟨hsel.mp ⟨hc, he, ho⟩, hw, hp, ht, hcap⟩
  · rintro ⟨hr, hw, hp, ht, hcap⟩
    obtain ⟨hc, he, ho⟩ := hsel.mpr hr
    exact ⟨hc, hcap, he, ho, hw, hp, ht⟩

theorem transition (A : Prop) (s t j k : ℕ) (hst : s < t)
    (hk : k = Nat.succ j) :
    (A ∧ s < k ∧ k ≤ t) ↔
    (((A ∧ s < j ∧ j ≤ t) ∧
      ¬ ((A ∧ s < j ∧ j ≤ t) ∧ t = j)) ∨ (A ∧ s = j)) := by
  constructor
  · rintro ⟨ha, hs, ht⟩
    by_cases he : s = j
    · exact Or.inr ⟨ha, he⟩
    · refine Or.inl ⟨⟨ha, by omega, by omega⟩, ?_⟩
      intro h
      have := h.2
      omega
  · rintro (⟨h, hn⟩ | ⟨ha, he⟩)
    · have hne : t ≠ j := fun e => hn ⟨h, e⟩
      have hs := h.2.1
      have ht := h.2.2
      exact ⟨h.1, by omega, by omega⟩
    · exact ⟨ha, by omega, by omega⟩

def flowRule (d : Data) (x : Schedule) : Prop :=
  ∀ i p, (¬ aboard d x i 0 p) ∧
    ∀ j k : Visit, k.val = Nat.succ j.val →
      (aboard d x i k p ↔ remains d x i j p ∨ gets d x i j p)

theorem flowProof (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) : flowRule d x := by
  intro i p
  constructor
  · intro h
    exact (Nat.not_lt_zero _) h.2.1
  · intro j k hk
    exact transition (x.boardsOn p = i) (startN d p) (endN d p)
      j.val k.val (increasing d hd p) hk

theorem uniqueSum {α : Type} [AddCommMonoid α]
    (P : Trip → Visit → Prop) [∀ i j, Decidable (P i j)]
    (w : Trip → Visit → α) (a : Trip) (b : Visit)
    (h : ∀ i j, P i j ↔ a = i ∧ b = j) :
    (∑ i, ∑ j, if P i j then w i j else 0) = w a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · exact if_pos ((h a b).mpr ⟨rfl, rfl⟩)
    · intro j _ hj
      exact if_neg (fun hp => hj ((h a j).mp hp).2.symm)
    · intro hb
      exact (hb (Finset.mem_univ _)).elim
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun hp => hi ((h i j).mp hp).1.symm)
  · intro ha
    exact (ha (Finset.mem_univ _)).elim

def onceRule (d : Data) (x : Schedule) : Prop :=
  ∀ p,
    (∑ i : Trip, ∑ j : Visit, if gets d x i j p then (1 : ℕ) else 0) = 1 ∧
    (∑ i : Trip, ∑ j : Visit, if exitsN d x i j p then (1 : ℕ) else 0) = 1 ∧
    ∀ i j, exitsN d x i j p → j.val = endN d p

theorem onceProof (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) : onceRule d x := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · exact uniqueSum (fun i j => gets d x i j p)
      (fun _ _ => (1 : ℕ)) (x.boardsOn p) (startV d p)
      (fun i j => and_congr Iff.rfl (startIff d p j))
  · refine uniqueSum (fun i j => exitsN d x i j p)
      (fun _ _ => (1 : ℕ)) (x.boardsOn p) (endV d p) ?_
    intro i j
    change exitsN d x i j p ↔ _
    rw [exitsEq d x hd i j]
    exact Iff.rfl
  · intro i j h
    exact h.2.symm

def emptyRule (d : Data) (x : Schedule) : Prop :=
  ∀ i p, ¬ ((aboard d x i 19 p ∧ endN d p ≠ 19) ∨
    (x.boardsOn p = i ∧ startN d p = 19))

theorem emptyProof (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) : emptyRule d x := by
  intro i p
  have he : endN d p < 20 := by
    rw [endVal]
    exact (endV d p).isLt
  have hs := increasing d hd p
  rintro (⟨ha, hn⟩ | ⟨_, hb⟩)
  · have ht : 19 ≤ endN d p := ha.2.2
    exact hn (by omega)
  · omega

abbrev linked (x : Schedule) (i k : Trip) : Prop :=
  i < k ∧ x.successor i k = true

def edge (x : Schedule) (i k : Trip) : ℕ :=
  if linked x i k then 1 else 0

def orderedLinks (x : Schedule) : Prop :=
  ∀ i k, x.successor i k = true → i < k

theorem edgeEq (x : Schedule) (h : orderedLinks x) :
    edge x = fun i k => flag (x.successor i k) := by
  funext i k
  unfold edge flag
  by_cases hb : x.successor i k = true
  · have hl : linked x i k := ⟨h i k hb, hb⟩
    rw [if_pos hl, if_pos hb]
  · have hl : ¬ linked x i k := fun he => hb he.2
    rw [if_neg hl, if_neg hb]

def candFleet (x : Schedule) : Prop :=
  (∀ i k, k ≤ i → x.successor i k = false) ∧
  (∀ i, (∑ k, edge x i k) ≤ 1) ∧
  (∀ k, (∑ i, edge x i k) ≤ 1) ∧
  (∑ i, ∑ k, edge x i k) ≥ 20 - 8 ∧
  (∀ i k, linked x i k →
    3 ≤ x.departure k 0 - x.arrival i 19 ∧
    x.departure k 0 - x.arrival i 19 ≤ 8) ∧
  (∀ i k, linked x i k → x.departure k 0 ≥ x.departure i 19)

theorem fleetIff (x : Schedule) : refFleet x ↔ candFleet x := by
  constructor
  · rintro ⟨hr, hc, hn⟩
    have ht : orderedLinks x := fun i k h => (hr i k h).1
    unfold candFleet
    rw [edgeEq x ht]
    refine ⟨?_, fun i => (hc i).1, fun i => (hc i).2, ?_, ?_, ?_⟩
    · intro i k hle
      cases hb : x.successor i k with
      | false => rfl
      | true => exact (not_lt_of_ge hle (ht i k hb)).elim
    · change 20 - 8 ≤ ∑ i, ∑ k, flag (x.successor i k)
      omega
    · intro i k h
      have ht' := hr i k h.2
      exact ⟨ht'.2.1, ht'.2.2.1⟩
    · intro i k h
      exact (hr i k h.2).2.2.2
  · intro h
    have ht : orderedLinks x := by
      intro i k hb
      by_contra hn
      have hf := h.1 i k (le_of_not_gt hn)
      have he : true = false := hb.symm.trans hf
      cases he
    unfold candFleet at h
    rw [edgeEq x ht] at h
    obtain ⟨_, ho, hi, hn, hw, hs⟩ := h
    refine ⟨?_, fun i => ⟨ho i, hi i⟩, ?_⟩
    · intro i k hb
      have hl : linked x i k := ⟨ht i k hb, hb⟩
      have hw' := hw i k hl
      exact ⟨hl.1, hw'.1, hw'.2, hs i k hl⟩
    · change 20 - 8 ≤ ∑ i, ∑ k, flag (x.successor i k) at hn
      omega

def candFits (d : Data) (x : Schedule) : Prop :=
  flowRule d x ∧
  (∀ i j, rankRule d x i j) ∧
  (∀ i j, dwellRule d x i j) ∧
  (∀ i j, x.departure i j = x.arrival i j + x.dwell i j) ∧
  (∀ i (j : Fin 19), x.arrival i j.succ =
    x.departure i j.castSucc + d.travelTime j) ∧
  (∀ i, ∃ z : Int, x.departure i 0 = z) ∧
  (∀ i j, 360 + x.arrival i j ≥ 0) ∧
  (∀ i, x.departure i 19 ≤ 840) ∧
  (∀ (i : Fin 19) j, x.arrival i.succ j - x.departure i.castSucc j ≥ 6) ∧
  (∀ i j, capacityRule d x i j) ∧
  onceRule d x ∧
  emptyRule d x ∧
  candFleet x

theorem fitsIff (d : Data) (x : Schedule)
    (hd : ∀ p, d.origin p ≠ d.destination p) :
    refFits d x ↔ candFits d x := by
  constructor
  · rintro ⟨hv, ht, hm, hg, hf⟩
    have h := fun i j => (visitIff d x hd i j).mp (hv i j)
    exact ⟨flowProof d x hd,
      fun i j => (h i j).1,
      fun i j => (h i j).2.1,
      fun i j => (h i j).2.2.1,
      hm,
      fun i => (ht i).1,
      fun i j => (h i j).2.2.2.1,
      fun i => (ht i).2,
      hg,
      fun i j => (h i j).2.2.2.2,
      onceProof d x hd,
      emptyProof d x hd,
      (fleetIff x).mp hf⟩
  · rintro ⟨_, hr, hw, hp, hm, hz, ha, ht, hg, hc, _, _, hf⟩
    refine ⟨?_, fun i => ⟨hz i, ht i⟩, hm, hg, (fleetIff x).mpr hf⟩
    intro i j
    exact (visitIff d x hd i j).mpr
      ⟨hr i j, hw i j, hp i j, ha i j, hc i j⟩

def waitTerm (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : ℝ :=
  if gets d x i j p then x.departure i j - d.riderArrival p else 0

def candValue (d : Data) (x : Schedule) : ℝ :=
  ((1 : ℝ) / 2 / 1410) * (∑ i, ∑ j, ∑ p, waitTerm d x i j p) +
  ((3 : ℝ) / 10 / 114) *
    (∑ i : Fin 19, |x.departure i.succ 0 - x.departure i.castSucc 0 - 6|) -
  ((1 : ℝ) / 5 / 19) * ((∑ i, ∑ k, edge x i k : ℕ) : ℝ)

theorem waitSum (d : Data) (x : Schedule) :
    (∑ i, ∑ j, ∑ p, waitTerm d x i j p) =
    ∑ p, (x.departure (x.boardsOn p) (startV d p) - d.riderArrival p) := by
  calc
    (∑ i, ∑ j, ∑ p, waitTerm d x i j p) =
        ∑ i, ∑ p, ∑ j, waitTerm d x i j p := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ p, ∑ i, ∑ j, waitTerm d x i j p := Finset.sum_comm
    _ = ∑ p, (x.departure (x.boardsOn p) (startV d p) - d.riderArrival p) := by
          apply Finset.sum_congr rfl
          intro p _
          exact uniqueSum (fun i j => gets d x i j p)
            (fun i j => x.departure i j - d.riderArrival p)
            (x.boardsOn p) (startV d p)
            (fun i j => and_congr Iff.rfl (startIff d p j))

theorem castTripSum (s : Finset Trip) (f : Trip → ℕ) :
    ((∑ i in s, f i : ℕ) : ℝ) = ∑ i in s, (f i : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add, ih]

theorem valueEq (d : Data) (x : Schedule) (hx : refFits d x) :
    candValue d x = refValue d x := by
  have ht : orderedLinks x :=
    fun i k h => (hx.2.2.2.2.1 i k h).1
  have he : ((∑ i, ∑ k, edge x i k : ℕ) : ℝ) =
      ∑ i, ∑ k, ((flag (x.successor i k) : ℕ) : ℝ) := by
    rw [edgeEq x ht, castTripSum]
    apply Finset.sum_congr rfl
    intro i _
    exact castTripSum _ _
  unfold candValue refValue
  rw [waitSum d x, he]
  ring

end
end P0110

-- Every accepted input has strictly ordered visits, so both lifts keep the same schedule and value.
theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    have hvalid : ∀ r, WholeReference.Data.origin d r ≠
        WholeReference.Data.destination d r := hd.1
    have href : P0110.refFits d x := hx
    refine ⟨x, ?_, rfl, ?_⟩
    · change P0110.candFits d x
      exact (P0110.fitsIff d x hvalid).mp href
    · change P0110.candValue d x = P0110.refValue d x
      exact P0110.valueEq d x href
  · intro d hd x hx
    have hvalid : ∀ r, WholeReference.Data.origin d r ≠
        WholeReference.Data.destination d r := hd.1
    have hcand : P0110.candFits d x := hx
    have href := (P0110.fitsIff d x hvalid).mpr hcand
    refine ⟨x, ?_, rfl, ?_⟩
    · exact href
    · change P0110.refValue d x = P0110.candValue d x
      exact (P0110.valueEq d x href).symm

#print axioms verified
