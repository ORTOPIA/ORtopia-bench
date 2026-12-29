import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

namespace P0009Proof

open WholeReference
open scoped BigOperators

noncomputable section

def referenceFlag (b : Bool) : ℝ := if b then 1 else 0

open Classical
attribute [local instance] Classical.propDecidable

def realFlag (b : Bool) : ℝ := if b = true then 1 else 0

def countFlag (b : Bool) : ℕ := if b = true then 1 else 0

theorem flag_eq (b : Bool) : referenceFlag b = realFlag b := by
  cases b <;> norm_num [referenceFlag, realFlag]

theorem flag_order (b c : Bool) :
    referenceFlag b ≤ referenceFlag c ↔ (b = true → c = true) := by
  cases b <;> cases c <;> norm_num [referenceFlag]

theorem flag_count {p : Parameter} (b : L p → Bool) :
    (∑ l, referenceFlag (b l)) ≤ 1 ↔ (∑ l, countFlag (b l)) ≤ 1 := by
  have he (s : Finset (L p)) :
      (∑ l in s, referenceFlag (b l)) =
        ((∑ l in s, countFlag (b l) : ℕ) : ℝ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, Nat.cast_add, ← ih]
      cases b l <;> norm_num [referenceFlag, countFlag]
  have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [he Finset.univ, ← h1, Nat.cast_le]

theorem balance (s y z : ℝ) : s - y + z = s + z - y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]

theorem expansion_eq {p : Parameter} (d : Input p) (x : Plan p)
    (a : N p) (j : J p) :
    (∑ l, d.expansion j l * referenceFlag (x.activated a l)) =
      (∑ l, d.expansion j l * realFlag (x.activated a l)) := by
  refine Finset.sum_congr rfl ?_
  intro l _
  exact congrArg (fun t : ℝ => d.expansion j l * t) (flag_eq _)

-- The identity lift preserves every constraint, including on empty index sets.
theorem feasible_iff {p : Parameter} (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨hneed, hsite, hship, hcount, hstay⟩
    refine ⟨⟨fun n j => (hsite n j).2.2.2.2.2,
                hship,
                fun n i => (hneed n i).2,
                fun n j => ⟨(hsite n j).2.2.2.1, (hsite n j).2.2.2.2.1⟩⟩,
            fun n => (flag_count (p := p) (x.activated n)).mp (hcount n),
            ?_, ?_, ?_, ?_, ?_,
            fun n j => (hsite n j).2.1,
            fun n i => (hneed n i).1⟩
    · intro a n l hp hb
      exact (flag_order (x.activated a l) (x.activated n l)).mp
        (hstay n a l hp) hb
    · intro n j hp
      have hi := (hsite n j).1
      rw [hp] at hi
      exact hi.trans (balance _ _ _)
    · intro n j hp
      have hc := (hsite n j).2.2.1
      rw [hp] at hc
      exact hc
    · intro a n j hp
      have hi := (hsite n j).1
      rw [hp] at hi
      exact hi.trans (balance _ _ _)
    · intro a n j hp
      have hc := (hsite n j).2.2.1
      rw [hp] at hc
      exact hc.trans
        (congrArg (fun t : ℝ => x.capacity a j + t) (expansion_eq d x a j))
  · rintro ⟨⟨hprod, hship, hshort, hpos⟩, hcount, hstay,
      hstock, hcap, hinv, hgrowth, hlim, hneed⟩
    refine ⟨fun n i => ⟨hneed n i, hshort n i⟩,
            ?_, hship,
            fun n => (flag_count (p := p) (x.activated n)).mpr (hcount n),
            ?_⟩
    · intro n j
      refine ⟨?_, hlim n j, ?_, (hpos n j).1, (hpos n j).2, hprod n j⟩
      · cases hp : d.parent n with
        | none =>
          exact (hstock n j hp).trans (balance _ _ _).symm
        | some a =>
          exact (hinv a n j hp).trans (balance _ _ _).symm
      · cases hp : d.parent n with
        | none => exact hcap n j hp
        | some a =>
          exact (hgrowth a n j hp).trans
            (congrArg (fun t : ℝ => x.capacity a j + t)
              (expansion_eq d x a j).symm)
    · intro n a l hp
      exact (flag_order (x.activated a l) (x.activated n l)).mpr
        (hstay a n l hp)

def trialMass {p : Parameter} (d : Input p) (k : ℕ) : N p → ℝ :=
  Nat.rec (motive := fun _ => N p → ℝ)
    (fun n => if d.parent n = none then 1 else 0)
    (fun _ prev n =>
      if d.parent n = none then 1 else
        ∑ a, prev a * (if d.parent n = some a then d.conditionalProb n else 0))
    k

def trialCost {p : Parameter} (d : Input p) (x : Plan p) (n : N p) : ℝ :=
  (∑ j, d.holding j * x.inventory n j) +
  (∑ j, d.productionCost n j * x.production n j) +
  (∑ i, ∑ j, d.freight n i j * x.shipment n i j) +
  (∑ i, d.shortageCost i * x.shortage n i) +
  (∑ l, d.activateCost l * realFlag (x.activated n l))

theorem cost_eq {p : Parameter} (d : Input p) (x : Plan p) (n : N p) :
    (∑ j, (d.holding j * x.inventory n j +
      d.productionCost n j * x.production n j +
      ∑ i, d.freight n i j * x.shipment n i j)) +
      (∑ i, d.shortageCost i * x.shortage n i) +
      (∑ l, referenceFlag (x.activated n l) * d.activateCost l) =
    trialCost d x n := by
  have ha :
      (∑ l, referenceFlag (x.activated n l) * d.activateCost l) =
      (∑ l, d.activateCost l * realFlag (x.activated n l)) := by
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [flag_eq, mul_comm]
  unfold trialCost
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ha]

-- Every accepted tree has depth bounded by its node indices, so the probability
-- recursions agree at the required horizon without artificial inputs.
theorem mass_agrees {p : Parameter} (d : Input p)
    (hd : (model p).accepts d)
    (w : ℕ → N p → ℝ)
    (hz : ∀ n, w 0 n = 1)
    (hs : ∀ k n, w (k + 1) n =
      (d.parent n).elim 1 (fun a => d.conditionalProb n * w k a)) :
    ∀ (k : ℕ) (n : N p), n.val ≤ k → w k n = trialMass d k n := by
  obtain ⟨hroot, hparent, _⟩ := hd
  intro k
  induction k with
  | zero =>
    intro n hn
    have he : n = 0 := Fin.ext (Nat.le_antisymm hn (Nat.zero_le _))
    subst n
    rw [hz]
    change (1 : ℝ) = (if d.parent 0 = none then 1 else 0)
    exact (if_pos hroot).symm
  | succ k ih =>
    intro n hn
    rw [hs]
    change (d.parent n).elim (1 : ℝ)
        (fun a => d.conditionalProb n * w k a) =
      (if d.parent n = none then 1 else
        ∑ a, trialMass d k a *
          (if d.parent n = some a then d.conditionalProb n else 0))
    by_cases he : n = 0
    · subst n
      simp [hroot, Option.elim]
    · obtain ⟨a, ha, hlt, _⟩ := hparent n he
      have hak : a.val ≤ k :=
        Nat.le_of_lt_succ (lt_of_lt_of_le hlt hn)
      have hne : d.parent n ≠ none := by simp [ha]
      rw [if_neg hne, Finset.sum_eq_single a]
      · rw [if_pos ha, ha]
        exact (congrArg (fun t : ℝ => d.conditionalProb n * t)
          (ih a hak)).trans (mul_comm _ _)
      · intro j _ hja
        have hj : d.parent n ≠ some j := by
          intro hj
          exact hja (Option.some.inj (hj.symm.trans ha))
        rw [if_neg hj, mul_zero]
      · intro h
        exact (h (Finset.mem_univ a)).elim

theorem node_sum_eq {p : Parameter} {f g : N p → ℝ}
    (h : ∀ n : N p, f n = g n) :
    (∑ n : N p, f n) = (∑ n : N p, g n) := by
  exact Finset.sum_congr rfl (fun n _ => h n)

theorem value_eq {p : Parameter} (d : Input p)
    (hd : (model p).accepts d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  suffices h : (model p).value d x =
      ∑ n : N p, trialMass d p.descendants n * trialCost d x n from h
  unfold model
  apply node_sum_eq (p := p)
  intro n
  refine congrArg₂ (fun a b : ℝ => a * b) ?_ (cost_eq d x n)
  generalize hk : p.descendants = k
  have hn : n.val ≤ k :=
    (Nat.le_of_lt_succ n.isLt).trans (Nat.le_of_eq hk)
  clear hk
  revert n
  revert k
  refine mass_agrees d hd _ ?_ ?_
  · intro n
    rfl
  · intro k n
    rfl

end

end P0009Proof

theorem verified : ∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (P0009Proof.feasible_iff (p := p) d x).mp hx, rfl,
      (P0009Proof.value_eq (p := p) d hd x).symm⟩
  · intro d hd x hx
    exact ⟨x, (P0009Proof.feasible_iff (p := p) d x).mpr hx, rfl,
      P0009Proof.value_eq (p := p) d hd x⟩

#print axioms verified
