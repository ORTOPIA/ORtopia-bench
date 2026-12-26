import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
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

namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen

open scoped BigOperators
namespace OrtopiaAssembly
open WholeReference
variable {p : Parameter}
abbrev b01 (b : Bool) : ℝ := if b = true then 1 else 0
abbrev rel (x : Plan p) (i v : V p) := ∑ l, b01 (x.released i v l)
def alignment (x : Plan p) :=
  (∀ v, (∑ l, b01 (x.lane v l)) = 1) ∧
  (∀ v l, (∑ i, b01 (x.released i v l)) ≤ b01 (x.lane v l)) ∧
  (∀ i v l, i < v → x.released i v l = false)
theorem nonneg (b : Bool) : 0 ≤ b01 b := by cases b <;> simp [b01]
theorem relNonneg (x : Plan p) (i v : V p) : 0 ≤ rel x i v :=
  Finset.sum_nonneg (fun _ _ => nonneg _)
theorem relLimit {x : Plan p} (ha : alignment x) (v : V p) :
    (∑ i, rel x i v) ≤ 1 := by
  unfold rel
  rw [Finset.sum_comm, ← ha.1 v]
  exact Finset.sum_le_sum (fun l _ => ha.2.1 v l)
theorem singleRel {x : Plan p} (ha : alignment x) (i v : V p) : rel x i v ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun a => rel x a v)
    (fun _ _ => relNonneg ..) (Finset.mem_univ i)) (relLimit ha v)
theorem usesLane {x : Plan p} (ha : alignment x) (i v : V p) (l : L p) :
    b01 (x.released i v l) ≤ b01 (x.lane v l) :=
  le_trans (Finset.single_le_sum (f := fun a => b01 (x.released a v l))
    (fun _ _ => nonneg _) (Finset.mem_univ i)) (ha.2.1 v l)
theorem uniqueLane {x : Plan p} (ha : alignment x) (i v : V p) (l : L p)
    (hl : x.lane v l = true) : rel x i v = b01 (x.released i v l) := by
  unfold rel
  rw [Finset.sum_eq_single l]
  · intro k _ hk
    have h0 := Finset.sum_erase_add Finset.univ (fun t => b01 (x.lane v t)) (Finset.mem_univ l)
    dsimp only at h0
    rw [ha.1 v, hl, show b01 true = 1 by rfl] at h0
    have h1 := Finset.single_le_sum (f := fun t => b01 (x.lane v t))
      (fun _ _ => nonneg _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    apply le_antisymm _ (nonneg _)
    exact le_trans (usesLane ha i v k) (le_trans h1 (by linarith))
  · simp

theorem fifoRule {x : Plan p} (ha : alignment x) (a v i : V p) (l : L p) :
    (b01 (x.lane a l) + b01 (x.lane v l) + rel x i v - 2 ≤
      ∑ t, if a ≤ t ∧ t < i then rel x t a else 0) ↔
    (b01 (x.lane a l) + b01 (x.released i v l) ≤
      (∑ t, if a ≤ t ∧ t < i then b01 (x.released t a l) else 0) + 1) := by
  have z1 : 0 ≤ ∑ t, if a ≤ t ∧ t < i then rel x t a else 0 :=
    Finset.sum_nonneg (fun _ _ => by split; exact relNonneg ..; exact le_rfl)
  have z2 : 0 ≤ ∑ t, if a ≤ t ∧ t < i then b01 (x.released t a l) else 0 :=
    Finset.sum_nonneg (fun _ _ => by split; exact nonneg _; exact le_rfl)
  have u := singleRel ha i v
  have r := usesLane ha i v l
  by_cases h1 : x.lane a l = true
  · by_cases h2 : x.lane v l = true
    · simp only [uniqueLane ha _ a l h1, uniqueLane ha _ v l h2, h1, h2,
        show b01 true = 1 by rfl]
      constructor <;> intro h <;> linarith
    · simp only [b01, if_neg h2, if_pos h1] at r ⊢
      constructor <;> intro h <;> linarith
  · have w : b01 (x.lane v l) ≤ 1 := by cases h : x.lane v l <;> simp [b01]
    rw [show b01 (x.lane a l) = 0 from if_neg h1]
    constructor <;> intro h <;> linarith

theorem omit {x : Plan p} (ha : alignment x) (i v : V p) (l : L p) :
    (if v ≤ i then b01 (x.released i v l) else 0) = b01 (x.released i v l) := by
  by_cases h : v ≤ i
  · exact if_pos h
  · rw [if_neg h, ha.2.2 i v l (lt_of_not_ge h)]
    rfl
theorem stock {x : Plan p} (ha : alignment x) (i : V p) (l : L p) :
    (∑ t, if t ≤ i then ∑ v, b01 (x.released t v l) else 0) ≤
    ∑ t, if t ≤ i then b01 (x.lane t l) else 0 := by
  have b (t : V p) : (if t ≤ i then ∑ v, b01 (x.released t v l) else 0) =
      ∑ v, if t ≤ i then b01 (x.released t v l) else 0 := by
    by_cases ht : t ≤ i <;> simp [ht]
  simp_rw [b]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : v ≤ i
  · rw [if_pos h]
    refine le_trans ?_ (ha.2.1 v l)
    exact Finset.sum_le_sum (fun t _ => by split; exact le_rfl; exact nonneg _)
  · rw [if_neg h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro t _
    split
    · rename_i ht
      rw [ha.2.2 t v l (lt_of_le_of_lt ht (lt_of_not_ge h))]
      rfl
    · rfl

theorem capSplit (x : Plan p) (i : V p) (l : L p) :
    (∑ t, if t ≤ i then b01 (x.lane t l) - ∑ v, b01 (x.released t v l) else 0) =
    (∑ t, if t ≤ i then b01 (x.lane t l) else 0) -
      ∑ t, if t ≤ i then ∑ v, b01 (x.released t v l) else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t ≤ i <;> simp [h]

theorem switch {x : Plan p} (ha : alignment x) (i : V p) :
    (↑(1 - ∑ l, if x.released i i l = true then (1 : ℕ) else 0 : ℕ) : ℝ) =
      1 - rel x i i := by
  have h : (∑ l, if x.released i i l = true then (1 : ℕ) else 0) ≤ 1 := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    exact singleRel ha i i
  rw [Nat.cast_sub h]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

theorem relSwap (x : Plan p) (i : V p) :
    (∑ l, ∑ v, b01 (x.released i v l)) = ∑ v, rel x i v := Finset.sum_comm

theorem deviation (d : Input p) (x : Plan p) (v : V p) (w : W p) :
    (∑ k, if k ≤ v then ∑ i, ∑ j, d.requirement j w * b01 (x.placedConfig i k j) else 0) =
     ∑ j, d.requirement j w * ∑ k, if k ≤ v then ∑ i, b01 (x.placedConfig i k j) else 0 := by
  symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k ≤ v
  · simp only [if_pos h, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [h]

theorem leSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) ≤ n ↔ (∑ i, (f i : ℝ)) ≤ (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_le]
theorem eqSum {α : Type} [Fintype α] (f : α → ℕ) (n : ℕ) :
    (∑ i, f i) = n ↔ (∑ i, (f i : ℝ)) = (n : ℝ) := by
  rw [← Nat.cast_sum, Nat.cast_inj]
theorem addLe (x y z : ℕ) : x + y ≤ z ↔ (x : ℝ) + (y : ℝ) ≤ (z : ℝ) := by
  rw [← Nat.cast_add, Nat.cast_le]
theorem oneLe (x y : ℕ) : x + 1 ≤ y + 1 ↔ x ≤ y := Nat.add_le_add_iff_right
theorem wnd1 (x y z : ℕ) : x + 1 + y ≤ z + 1 ↔ x + y ≤ z := by omega
theorem wnd2 (x y z : ℕ) : z + 1 ≤ x + 1 + y ↔ z ≤ x + y := by omega
theorem positive (x : ℕ) : 2 ≤ x + 1 ↔ 0 < x := by omega
theorem noEarly (b : Bool) : (if b = true then 1 else 0 : ℕ) = 0 ↔ b = false := by
  cases b <;> simp
theorem absSplit (x y z : ℝ) : |x - y| ≤ z ↔ (x-y ≤ z ∧ y-x ≤ z) := by
  rw [abs_le]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem mark (b : Bool) : (if b = true then (1 : ℝ) else 0) = b01 b := rfl
theorem natSumBound (i j k : ℕ) : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) ↔ i + j ≤ k := by
  rw [← Nat.cast_add, Nat.cast_le]
theorem fifoSum (x y a b : ℝ) : x + y + a + b ≤ 3 ↔ a + b + (x + y) ≤ 3 := by
  rw [add_assoc (x+y) a b, add_comm (x+y)]
theorem delay (a b c : ℝ) : (1 - a)*b + 1 ≤ c ↔ 1 + b*(1-a) ≤ c := by
  rw [mul_comm, add_comm]
theorem posRank (a b c : ℝ) : 1 + a - b ≤ c ∧ c ≤ 1 + a + b ↔
    a + 1 ≤ c + b ∧ c ≤ a + 1 + b := by rw [add_comm (1 : ℝ), sub_le_iff_le_add]
theorem relRank (a b c : ℝ) : 1 - a ≤ b - c ↔ c + 1 ≤ b + a := by
  constructor <;> intro h <;> linarith
end OrtopiaAssembly
open OrtopiaAssembly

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
  | ortopia_try 3000000 =>
    apply Pilot.Finding.equivalent
    intro p
    have L (d : GInput p) (x : GPlan p) : (gold p).feasible d x → alignment x := by
      intro hx
      exact ⟨fun i => (hx.2.2.2.2.1 i).1,
        hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hx.2.2.2.2.2.2.2.1⟩
    have R (d : GInput p) (x : GPlan p) : (submitted p).feasible d x → alignment x := by
      intro hx
      obtain ⟨⟨_,_,_,early⟩,_,_,_,_,_,lane,_,_,_,_,lim,_⟩ := hx
      simp only [noEarly, ge_iff_le, gt_iff_lt, eqSum, leSum, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_zero, Nat.cast_one, mark] at early lane lim
      refine ⟨lane, ?_, early⟩
      intro v l
      have h := lim v l
      have eq (i : WholeReference.V p) :
          (if v ≤ i then b01 (x.released i v l) else 0) = b01 (x.released i v l) := by
        by_cases he : v ≤ i
        · exact if_pos he
        · rw [if_neg he, early i v l (lt_of_not_ge he)]
          rfl
      simp only [eq] at h
      exact h
    have H (d : GInput p) (x : GPlan p) (ha : alignment x) :
        (gold p).feasible d x ↔ (submitted p).feasible d x := by
      have hx : True := trivial
      simp only [gold, WholeReference.model, submitted]
      ortopia_open hx [bit, carPos, pos, ideal, body, colour, releases]
      simp only [ge_iff_le, gt_iff_lt, wnd1, wnd2, positive, oneLe, noEarly]
      simp only [eqSum, leSum, addLe, Nat.cast_sum, Nat.cast_ite, Nat.cast_add,
        Nat.cast_mul, switch ha, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mark]
      simp only [omit ha, relSwap, capSplit, deviation, absSplit, natSumBound,
        delay, posRank, relRank, fifoSum]
      constructor
      · rintro ⟨choice,bal,win,ch,lanes,fill,fifo,early,ex,lim,_,del,dr,rr,cap,laneLim,
          cfg,inter,dev⟩
        refine ⟨⟨fun i => ⟨(ch i).1,(ch i).2.1⟩, fun i j => (cfg i j).2,
          fun i w => (dev i w).1, early⟩, choice, bal, fun m i => win i m,
          ?_, ?_, fun i => (lanes i).1, fun i => (lanes i).2, fill,
          fun l v a b => fifo a b v l, lim, laneLim, ?_, ?_, del, dr,
          fun v i => rr i v, fun i j => (cfg i j).1, ?_, fun i w => (dev i w).2⟩
        · intro b i
          simpa only [Finset.sum_sub_distrib] using (ch i).2.2.1 b
        · intro m i
          simpa only [Finset.sum_sub_distrib] using (ch i).2.2.2 m
        · exact fun l a v i h => (fifoRule ha a v i l).mp (ex a v i l h.1 h.2)
        · exact fun i l => ⟨stock ha i l, by simpa only [sub_le_iff_le_add,add_comm] using cap i l⟩
        · intro i v j
          have h := inter i v j
          exact ⟨h.2.1,h.1,by simpa only [add_comm] using h.2.2⟩
      · rintro ⟨⟨ch,box,dn,early⟩,choice,bal,win,body,colour,lane,slot,fill,fifo,lim,
          laneLim,ex,cap,del,dr,rr,cfg,inter,dev⟩
        refine ⟨choice,bal,fun i m => win m i, ?_,fun i => ⟨lane i,slot i⟩,fill,
          fun a b v l => fifo l v a b, early, ?_,lim,relLimit ha,del,dr,
          fun i v => rr v i,?_,laneLim,fun i j => ⟨cfg i j, box i j⟩,?_,
          fun i w => ⟨dn i w, dev i w⟩⟩
        · intro i
          refine ⟨(ch i).1,(ch i).2,?_,?_⟩
          · intro b
            simpa only [Finset.sum_sub_distrib] using body b i
          · intro m
            simpa only [Finset.sum_sub_distrib] using colour m i
        · exact fun a v i l h g => (fifoRule ha a v i l).mpr (ex l a v i ⟨h,g⟩)
        · exact fun i l => by simpa only [sub_le_iff_le_add,add_comm] using (cap i l).2
        · intro i v j
          have h := inter i v j
          exact ⟨h.2.1,h.1,by simpa only [add_comm] using h.2.2⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(H d x (L d x h)).mp h,rfl,rfl⟩
    · exact fun d _ x h => ⟨x,(H d x (R d x h)).mpr h,rfl,rfl⟩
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
