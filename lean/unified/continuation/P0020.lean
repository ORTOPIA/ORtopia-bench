import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

noncomputable section
open scoped BigOperators

namespace CarCheck

open WholeReference

variable {p : Parameter}

private def mark (b : Bool) : ℝ := if b then 1 else 0

private def place {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

private def size (p : Parameter) : ℝ := (p.followingCars : ℝ) + 1

private def paint (x : Plan p) (i : V p) (m : M p) : ℝ :=
  ∑ b, ∑ j, mark (x.specification i b m j)

private def shell (x : Plan p) (i : V p) (b : B p) : ℝ :=
  ∑ m, ∑ j, mark (x.specification i b m j)

private def position (x : Plan p) (i : V p) : ℝ :=
  ∑ j, place j * mark (x.downstream i j)

private def sent (x : Plan p) (i v : V p) : ℝ :=
  ∑ l, mark (x.released i v l)

private def history (x : Plan p) (i : V p) : ℝ :=
  ∑ a, if a < i then ∑ v, sent x a v else 0

private def average (d : Input p) (w : W p) : ℝ :=
  (∑ j, d.requirement j w * ∑ b, ∑ m, (d.demand b m j : ℝ)) / size p

private def actual (d : Input p) (x : Plan p) (v : V p) (w : W p) : ℝ :=
  ∑ j, d.requirement j w *
    ∑ a, if a ≤ v then ∑ i, mark (x.placedConfig i a j) else 0

private def level (d : Input p) (x : Plan p) (v : V p) (w : W p) : ℝ :=
  ∑ a, if a ≤ v then
    ∑ j, d.requirement j w * ∑ i, mark (x.placedConfig i a j)
    else 0

private theorem sumMono {α : Type} (s : Finset α) (f g : α → ℝ)
    (h : ∀ i, f i ≤ g i) : (∑ i in s, f i) ≤ ∑ i in s, g i := by
  exact Finset.sum_le_sum (fun i _ => h i)

private theorem sumNN {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := by
  simpa using sumMono Finset.univ (fun _ => (0 : ℝ)) f h

private theorem below {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ i, 0 ≤ f i) (a : α) : f a ≤ ∑ i, f i := by
  classical
  have e := sumMono Finset.univ (fun i => if i = a then f a else 0) f
    (by
      intro i
      by_cases hi : i = a
      · subst i
        simp
      · simpa only [if_neg hi] using h i)
  simpa using e

private theorem otherZero {α : Type} [Fintype α] (f : α → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hs : (∑ i, f i) = 1)
    {a : α} (ha : f a = 1) {b : α} (hb : b ≠ a) : f b = 0 := by
  classical
  have h : f a + f b ≤ ∑ i, f i := by
    have e := sumMono Finset.univ
      (fun i => (if i = a then f a else 0) + (if i = b then f b else 0)) f
      (by
        intro i
        by_cases hia : i = a
        · subst i
          simp [Ne.symm hb]
        · by_cases hib : i = b
          · subst i
            simp [hb]
          · simpa only [if_neg hia, if_neg hib, add_zero] using hn i)
    simpa [Finset.sum_add_distrib] using e
  exact le_antisymm (by linarith only [h, hs, ha]) (hn b)

private def discrete (r : ℝ) : Prop := r = 0 ∨ 1 ≤ r

private theorem discreteNN {r : ℝ} (h : discrete r) : 0 ≤ r := by
  rcases h with h | h
  · rw [h]
  · exact le_trans zero_le_one h

private theorem markDiscrete (b : Bool) : discrete (mark b) := by
  cases b <;> simp [discrete, mark]

private theorem markNN (b : Bool) : 0 ≤ mark b :=
  discreteNN (markDiscrete b)

private theorem markLE (b : Bool) : mark b ≤ 1 := by
  cases b <;> simp [mark]

private theorem markTrue : mark true = 1 := by
  simp [mark]

private theorem markFalse : mark false = 0 := by
  simp [mark]

private theorem boolCases (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem discreteSum {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ i, discrete (f i)) : discrete (∑ i, f i) := by
  classical
  by_cases hz : ∀ i, f i = 0
  · left
    simp [hz]
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    right
    exact le_trans (Or.resolve_left (h i) hi)
      (below f (fun j => discreteNN (h j)) i)

private theorem discreteUnit {r : ℝ} (h : discrete r) (hu : r ≤ 1) :
    r = 0 ∨ r = 1 := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_antisymm hu h)

private theorem chooseOne {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ i, discrete (f i)) (hs : (∑ i, f i) = 1) :
    ∃ a, f a = 1 ∧ ∀ b, b ≠ a → f b = 0 := by
  classical
  have hn : ∀ i, 0 ≤ f i := fun i => discreteNN (h i)
  by_cases hz : ∀ i, f i = 0
  · have he : (∑ i, f i) = 0 := by simp [hz]
    exfalso
    linarith only [he, hs]
  · obtain ⟨a, ha⟩ := not_forall.mp hz
    have hu : f a ≤ 1 := (below f hn a).trans_eq hs
    have he : f a = 1 :=
      le_antisymm hu (Or.resolve_left (h a) ha)
    exact ⟨a, he, fun b hb => otherZero f hn hs he hb⟩

private theorem castSum {α : Type} (s : Finset α) (f : α → ℕ) :
    (↑(∑ i in s, f i) : ℝ) = ∑ i in s, (f i : ℝ) := by
  exact Nat.cast_sum _ _

private theorem scalarSum {α : Type} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    c * (∑ i in s, f i) = ∑ i in s, c * f i := by
  exact Finset.mul_sum _ _ _

private theorem natEq (a b : ℕ) : a = b ↔ (a : ℝ) = (b : ℝ) := by
  simp

private theorem natLe (a b : ℕ) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := by
  simp

private theorem sumEqCast {α : Type} [Fintype α] (f : α → ℕ) (k : ℕ) :
    ((∑ i, f i) = k) ↔ (↑(∑ i, f i) : ℝ) = (k : ℝ) :=
  natEq _ _

private theorem sumLeCast {α : Type} [Fintype α] (f : α → ℕ) (k : ℕ) :
    ((∑ i, f i) ≤ k) ↔ (↑(∑ i, f i) : ℝ) ≤ (k : ℝ) :=
  natLe _ _

private theorem leSumCast {α : Type} [Fintype α] (f : α → ℕ) (k : ℕ) :
    (k ≤ ∑ i, f i) ↔ (k : ℝ) ≤ (↑(∑ i, f i) : ℝ) :=
  natLe _ _

private theorem geSumCast {α : Type} [Fintype α] (f : α → ℕ) (k : ℕ) :
    ((∑ i, f i) ≥ k) ↔ (k : ℝ) ≤ (↑(∑ i, f i) : ℝ) :=
  natLe _ _

private theorem ifLeCast (P : Prop) [h : Decidable P] (a b k : ℕ) :
    (@ite ℕ P h a b ≤ k) ↔
      (↑(@ite ℕ P h a b) : ℝ) ≤ (k : ℝ) :=
  natLe _ _

private theorem castIf (P : Prop) [h : Decidable P] (a b : ℕ) :
    (↑(@ite ℕ P h a b) : ℝ) = @ite ℝ P h (a : ℝ) (b : ℝ) := by
  by_cases hp : P
  · simp [hp]
  · simp [hp]

private theorem normalizeMark (b : Bool) [h : Decidable (b = true)] :
    @ite ℝ (b = true) h 1 0 = mark b := by
  cases b <;> simp [mark]

private theorem normalizeLT {n : ℕ} (a b : Fin n)
    [h : Decidable (a.val < b.val)] (r : ℝ) :
    @ite ℝ (a.val < b.val) h r 0 = (if a < b then r else 0) := by
  by_cases e : a < b
  · have e' : a.val < b.val := e
    simp [e, e']
  · have e' : ¬a.val < b.val := e
    simp [e, e']

private theorem normalizeLE {n : ℕ} (a b : Fin n)
    [h : Decidable (a.val ≤ b.val)] (r : ℝ) :
    @ite ℝ (a.val ≤ b.val) h r 0 = (if a ≤ b then r else 0) := by
  by_cases e : a ≤ b
  · have e' : a.val ≤ b.val := e
    simp [e, e']
  · have e' : ¬a.val ≤ b.val := e
    simp [e, e']

private def specs (x : Plan p) : Prop :=
  ∀ i, (∑ b, ∑ m, ∑ j, mark (x.specification i b m j)) = 1

private def lanesOK (x : Plan p) : Prop :=
  ∀ i, (∑ l, mark (x.lane i l)) = 1

private def rowsOK (x : Plan p) : Prop :=
  ∀ i, (∑ v, mark (x.downstream i v)) = 1

private def noEarly (x : Plan p) : Prop :=
  ∀ i v l, i < v → x.released i v l = false

private def eventBound (x : Plan p) : Prop :=
  ∀ i, (∑ v, sent x i v) ≤ 1

private def carBound (x : Plan p) : Prop :=
  ∀ v, (∑ i, sent x i v) ≤ 1

private def localLane (x : Plan p) : Prop :=
  ∀ i v l, mark (x.released i v l) ≤ mark (x.lane v l)

private def totalLane (x : Plan p) : Prop :=
  ∀ v l, (∑ i, mark (x.released i v l)) ≤ mark (x.lane v l)

private theorem paintDiscrete (x : Plan p) (i : V p) (m : M p) :
    discrete (paint x i m) :=
  discreteSum _ (fun b => discreteSum _ (fun j => markDiscrete _))

private theorem paintSum (x : Plan p) (hs : specs x) (i : V p) :
    (∑ m, paint x i m) = 1 := by
  unfold paint
  rw [Finset.sum_comm]
  exact hs i

private theorem paintChoice (x : Plan p) (hs : specs x) (i : V p) :
    ∃ m, paint x i m = 1 ∧ ∀ n, n ≠ m → paint x i n = 0 :=
  chooseOne (paint x i) (paintDiscrete x i) (paintSum x hs i)

private theorem paintOther (x : Plan p) (hs : specs x) (i : V p)
    {a b : M p} (ha : paint x i a = 1) (hb : b ≠ a) :
    paint x i b = 0 :=
  otherZero (paint x i) (fun m => discreteNN (paintDiscrete x i m))
    (paintSum x hs i) ha hb

private theorem paintLE (x : Plan p) (hs : specs x) (i : V p) (m : M p) :
    paint x i m ≤ 1 :=
  (below (paint x i) (fun a => discreteNN (paintDiscrete x i a)) m).trans_eq
    (paintSum x hs i)

private def segment {n : ℕ} (v : Fin (n+1)) (k : ℕ)
    (f : Fin (n+1) → ℝ) : ℝ :=
  ∑ i, if v ≤ i ∧ i.val ≤ v.val + k then f i else 0

-- A window contains exactly k+1 cars, so the colour bound is equivalent to a differing colour.
private theorem segmentOnes {n : ℕ} (v : Fin (n+1)) (k : ℕ)
    (hk : v.val + k ≤ n) :
    segment v k (fun _ => 1) = (k : ℝ) + 1 := by
  induction k with
  | zero =>
    have he : ∀ i : Fin (n+1), (v ≤ i ∧ i.val ≤ v.val + 0) ↔ i = v := by
      intro i
      constructor
      · intro h
        exact le_antisymm (show i ≤ v from h.2) h.1
      · intro h
        subst i
        exact ⟨le_rfl, le_rfl⟩
    simp only [segment, he]
    simp
  | succ k ih =>
    let a : Fin (n+1) := ⟨v.val + k.succ, by omega⟩
    have ha : a.val = v.val + k.succ := rfl
    have he :
        segment v k.succ (fun _ => 1) =
          segment v k (fun _ => 1) +
            ∑ i : Fin (n+1), if i = a then (1 : ℝ) else 0 := by
      unfold segment
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hia : i = a
      · subst i
        have hu : v ≤ a ∧ a.val ≤ v.val + k.succ :=
          ⟨show v.val ≤ a.val by omega, by omega⟩
        have hl : ¬(v ≤ a ∧ a.val ≤ v.val + k) := by
          intro h
          omega
        simp only [if_pos hu, if_neg hl, if_pos rfl, if_true, zero_add]
      · have hn : i.val ≠ v.val + k.succ := by
          intro h
          exact hia (Fin.ext (h.trans ha.symm))
        have hh : (v ≤ i ∧ i.val ≤ v.val + k.succ) ↔
            (v ≤ i ∧ i.val ≤ v.val + k) := by
          constructor
          · intro h
            exact ⟨h.1, by omega⟩
          · intro h
            exact ⟨h.1, by omega⟩
        simp only [hh, if_neg hia, add_zero]
    rw [he, ih (by omega)]
    simp

private def windowA (d : Input p) (x : Plan p) : Prop :=
  ∀ (v : V p) m, v.val + d.colourLimit ≤ p.followingCars →
    segment v d.colourLimit (fun i => paint x i m) ≤ (d.colourLimit : ℝ)

private def windowB (d : Input p) (x : Plan p) : Prop :=
  ∀ v : V p, v.val + 1 + d.colourLimit ≤ p.followingCars + 1 →
    ∃ u : V p, u.val ≥ v.val ∧ u.val + 1 ≤ v.val + 1 + d.colourLimit ∧
      ∃ a b : M p, a.val ≠ b.val ∧ paint x v a = 1 ∧ paint x u b = 1

private theorem windowIff (d : Input p) (x : Plan p) (hs : specs x) :
    windowA d x ↔ windowB d x := by
  constructor
  · intro h v hv
    have hk : v.val + d.colourLimit ≤ p.followingCars := by omega
    obtain ⟨m, hm, _⟩ := paintChoice x hs v
    by_contra hn
    have he : segment v d.colourLimit (fun i => paint x i m) =
        segment v d.colourLimit (fun _ => 1) := by
      unfold segment
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : v ≤ i ∧ i.val ≤ v.val + d.colourLimit
      · obtain ⟨b, hb, _⟩ := paintChoice x hs i
        have hbm : b = m := by
          by_contra hne
          apply hn
          refine ⟨i, hi.1, ?_, m, b, ?_, hm, hb⟩
          · omega
          · intro e
            exact hne (Fin.ext e.symm)
        subst b
        simp only [if_pos hi, hb]
      · simp only [if_neg hi]
    have bound := h v m hk
    rw [he, segmentOnes v d.colourLimit hk] at bound
    linarith only [bound]
  · intro h v m hk
    obtain ⟨u, huv, hu, a, b, hab, ha, hb⟩ := h v (by omega)
    have hmiss : ∃ z : V p, (v ≤ z ∧ z.val ≤ v.val + d.colourLimit) ∧
        paint x z m = 0 := by
      by_cases hma : m = a
      · subst m
        refine ⟨u, ⟨huv, by omega⟩, paintOther x hs u hb ?_⟩
        intro e
        exact hab (congrArg Fin.val e)
      · exact ⟨v, ⟨le_rfl, by omega⟩, paintOther x hs v ha hma⟩
    obtain ⟨z, hz, hzero⟩ := hmiss
    have he :
        (∑ i : V p, if i = z then (1 : ℝ) else 0) +
          segment v d.colourLimit (fun i => paint x i m) ≤
          segment v d.colourLimit (fun _ => 1) := by
      unfold segment
      rw [← Finset.sum_add_distrib]
      apply sumMono
      intro i
      by_cases hiz : i = z
      · subst i
        simp only [if_pos rfl, if_true, if_pos hz, hzero, add_zero, le_refl]
      · rw [if_neg hiz, zero_add]
        by_cases hi : v ≤ i ∧ i.val ≤ v.val + d.colourLimit
        · simp only [if_pos hi]
          exact paintLE x hs i m
        · simp only [if_neg hi, le_refl]
    rw [segmentOnes v d.colourLimit hk] at he
    have hone : (∑ i : V p, if i = z then (1 : ℝ) else 0) = 1 := by simp
    rw [hone] at he
    linarith only [he]

private theorem rowDescription (x : Plan p) (hr : rowsOK x) (i : V p) :
    ∃ j : V p, position x i = place j ∧
      (∀ v : V p, (∑ t, if v ≤ t then mark (x.downstream i t) else 0) =
        if v ≤ j then (1 : ℝ) else 0) ∧
      (∀ v : V p, (∑ t, if t ≤ v then mark (x.downstream i t) else 0) =
        if j ≤ v then (1 : ℝ) else 0) := by
  obtain ⟨j, hj, hzero⟩ := chooseOne
    (fun t => mark (x.downstream i t)) (fun t => markDiscrete _) (hr i)
  have eval : ∀ g : V p → ℝ → ℝ, (∀ t, g t 0 = 0) →
      (∑ t, g t (mark (x.downstream i t))) = g j 1 := by
    intro g hg
    rw [Finset.sum_eq_single j]
    · rw [hj]
    · intro t _ ht
      rw [hzero t ht, hg]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  refine ⟨j, ?_, ?_, ?_⟩
  · have h := eval (fun t r => place t * r) (by intro t; exact mul_zero _)
    simpa only [position, mul_one] using h
  · intro v
    exact eval (fun t r => if v ≤ t then r else 0) (by intro t; simp)
  · intro v
    exact eval (fun t r => if t ≤ v then r else 0) (by intro t; simp)

private theorem placeLT {n : ℕ} (a b : Fin n) :
    place a < place b ↔ a < b := by
  unfold place
  constructor
  · intro h
    have he : (a.val : ℝ) < (b.val : ℝ) := by linarith only [h]
    change a.val < b.val
    exact_mod_cast he
  · intro h
    have hn : a.val < b.val := h
    have he : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hn
    linarith only [he]

private theorem positionBounds (x : Plan p) (hr : rowsOK x) (i : V p) :
    1 ≤ position x i ∧ position x i ≤ size p := by
  obtain ⟨j, hj, _, _⟩ := rowDescription x hr i
  have hnat : j.val ≤ p.followingCars := Nat.le_of_lt_succ j.isLt
  have hjle : (j.val : ℝ) ≤ (p.followingCars : ℝ) := by exact_mod_cast hnat
  have hjnn : (0 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.zero_le j.val
  rw [hj]
  unfold place size
  constructor <;> linarith only [hjle, hjnn]

private def orderA (x : Plan p) : Prop :=
  ∀ i k v l, i < k →
    (∑ j, if v ≤ j then mark (x.downstream i j) else 0) +
    (∑ j, if j ≤ v then mark (x.downstream k j) else 0) +
    mark (x.lane i l) + mark (x.lane k l) ≤ 3

private def orderB (x : Plan p) : Prop :=
  ∀ i k : V p, i.val < k.val → ∀ l,
    x.lane i l = true ∧ x.lane k l = true → position x i < position x k

private theorem orderIff (x : Plan p) (hr : rowsOK x) :
    orderA x ↔ orderB x := by
  constructor
  · intro h i k hik l hl
    obtain ⟨a, ha, hia, _⟩ := rowDescription x hr i
    obtain ⟨b, hb, _, hkb⟩ := rowDescription x hr k
    rw [ha, hb, placeLT]
    by_contra hn
    have hba : b ≤ a := le_of_not_gt hn
    have he := h i k a l hik
    rw [hia a, hkb a, if_pos le_rfl, if_pos hba,
      hl.1, hl.2, markTrue] at he
    norm_num at he
  · intro h i k v l hik
    obtain ⟨a, ha, hia, _⟩ := rowDescription x hr i
    obtain ⟨b, hb, _, hkb⟩ := rowDescription x hr k
    rw [hia v, hkb v]
    have h1 : (if v ≤ a then (1 : ℝ) else 0) ≤ 1 := by
      split <;> norm_num
    have h2 : (if b ≤ v then (1 : ℝ) else 0) ≤ 1 := by
      split <;> norm_num
    rcases boolCases (x.lane i l) with hi | hi
    · rw [hi, markFalse]
      linarith only [h1, h2, markLE (x.lane k l)]
    · rcases boolCases (x.lane k l) with hk | hk
      · rw [hk, markFalse]
        linarith only [h1, h2, markLE (x.lane i l)]
      · have hp := h i k hik l ⟨hi, hk⟩
        rw [ha, hb, placeLT] at hp
        rw [hi, hk, markTrue]
        by_cases hva : v ≤ a
        · have hn : ¬b ≤ v := not_le.mpr (lt_of_le_of_lt hva hp)
          rw [if_neg hn]
          linarith only [h1]
        · rw [if_neg hva]
          linarith only [h2]

private theorem sentDiscrete (x : Plan p) (i v : V p) :
    discrete (sent x i v) :=
  discreteSum _ (fun l => markDiscrete _)

private theorem sentNN (x : Plan p) (i v : V p) :
    0 ≤ sent x i v :=
  discreteNN (sentDiscrete x i v)

private theorem sentPart (x : Plan p) (i v : V p) (l : L p) :
    mark (x.released i v l) ≤ sent x i v :=
  below (fun a => mark (x.released i v a)) (fun a => markNN _) l

private theorem sentLE (x : Plan p) (hr : eventBound x) (i v : V p) :
    sent x i v ≤ 1 :=
  le_trans (below (sent x i) (sentNN x i) v) (hr i)

private theorem sentOne (x : Plan p) (hr : eventBound x)
    (i v : V p) (l : L p) (h : x.released i v l = true) :
    sent x i v = 1 := by
  have he := sentPart x i v l
  rw [h, markTrue] at he
  exact le_antisymm (sentLE x hr i v) he

private theorem diagonal (x : Plan p) (hr : eventBound x) (i : V p) :
    sent x i i = 0 ∨ sent x i i = 1 :=
  discreteUnit (sentDiscrete x i i) (sentLE x hr i i)

private theorem historyNN (x : Plan p) (i : V p) : 0 ≤ history x i := by
  unfold history
  apply sumNN
  intro a
  by_cases ha : a < i
  · rw [if_pos ha]
    exact sumNN (sent x a) (sentNN x a)
  · rw [if_neg ha]

private theorem laneIff (x : Plan p) (hc : carBound x) :
    totalLane x ↔ localLane x := by
  constructor
  · intro h i v l
    exact le_trans
      (below (fun a => mark (x.released a v l)) (fun a => markNN _) i)
      (h v l)
  · intro h v l
    rcases boolCases (x.lane v l) with hl | hl
    · rw [hl, markFalse]
      have he : ∀ i, mark (x.released i v l) = 0 := by
        intro i
        have hi := h i v l
        rw [hl, markFalse] at hi
        exact le_antisymm hi (markNN _)
      simp [he]
    · rw [hl, markTrue]
      exact le_trans
        (sumMono Finset.univ (fun i => mark (x.released i v l))
          (fun i => sent x i v) (fun i => sentPart x i v l)) (hc v)

-- Unique lane assignment makes the total release of a car equal its release on its assigned lane.
private theorem fixedLane (x : Plan p) (hl : lanesOK x) (hs : localLane x)
    (i v : V p) (l : L p) (hv : x.lane v l = true) :
    sent x i v = mark (x.released i v l) := by
  have hvl : mark (x.lane v l) = 1 := by rw [hv, markTrue]
  unfold sent
  rw [Finset.sum_eq_single l]
  · intro a _ ha
    have hz := otherZero (fun j => mark (x.lane v j))
      (fun j => markNN _) (hl v) hvl ha
    exact le_antisymm ((hs i v a).trans_eq hz) (markNN _)
  · intro h
    exact False.elim (h (Finset.mem_univ l))

private def prior (x : Plan p) (i k : V p) : ℝ :=
  ∑ a, if k ≤ a ∧ a < i then sent x a k else 0

private theorem priorNN (x : Plan p) (i k : V p) : 0 ≤ prior x i k := by
  unfold prior
  apply sumNN
  intro a
  by_cases ha : k ≤ a ∧ a < i
  · rw [if_pos ha]
    exact sentNN x a k
  · rw [if_neg ha]

private theorem priorEq (x : Plan p) (hl : lanesOK x) (hs : localLane x)
    (he : noEarly x) (i k : V p) (l : L p) (hk : x.lane k l = true) :
    prior x i k = ∑ a, if a < i then mark (x.released a k l) else 0 := by
  unfold prior
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases hai : a < i
  · rw [if_pos hai]
    by_cases hka : k ≤ a
    · rw [if_pos (And.intro hka hai)]
      exact fixedLane x hl hs a k l hk
    · have hn : ¬(k ≤ a ∧ a < i) := fun h => hka h.1
      rw [if_neg hn, he a k l (lt_of_not_ge hka), markFalse]
  · have hn : ¬(k ≤ a ∧ a < i) := fun h => hai h.2
    rw [if_neg hn, if_neg hai]

private def priorityA (x : Plan p) : Prop :=
  ∀ k v i l, k < v → v ≤ i →
    mark (x.lane k l) + mark (x.lane v l) + sent x i v - 2 ≤ prior x i k

private def priorityB (x : Plan p) : Prop :=
  ∀ i v l, x.released i v l = true → ∀ k,
    k.val < v.val ∧ x.lane k l = true →
      1 ≤ ∑ a, if a < i then mark (x.released a k l) else 0

private theorem priorityIff (x : Plan p) (hl : lanesOK x) (hs : localLane x)
    (he : noEarly x) (hr : eventBound x) :
    priorityA x ↔ priorityB x := by
  constructor
  · intro h i v l hiv k hk
    have hvi : v ≤ i := by
      by_contra hn
      have hf := he i v l (lt_of_not_ge hn)
      rw [hiv] at hf
      cases hf
    have hv : x.lane v l = true := by
      rcases boolCases (x.lane v l) with hf | ht
      · have ha := hs i v l
        rw [hiv, hf, markTrue, markFalse] at ha
        norm_num at ha
      · exact ht
    have hh := h k v i l hk.1 hvi
    rw [hk.2, hv, markTrue, sentOne x hr i v l hiv,
      priorEq x hl hs he i k l hk.2] at hh
    linarith only [hh]
  · intro h k v i l hkv hvi
    have hn := priorNN x i k
    have hu := sentLE x hr i v
    rcases boolCases (x.lane k l) with hk | hk
    · rw [hk, markFalse]
      linarith only [hn, hu, markLE (x.lane v l)]
    · rcases boolCases (x.lane v l) with hv | hv
      · rw [hv, markFalse]
        linarith only [hn, hu, markLE (x.lane k l)]
      · rw [hk, hv, markTrue, fixedLane x hl hs i v l hv]
        rcases boolCases (x.released i v l) with hf | ht
        · rw [hf, markFalse]
          linarith only [hn]
        · have hh := h i v l ht k ⟨hkv, hk⟩
          rw [priorEq x hl hs he i k l hk, ht, markTrue]
          linarith only [hh]

private def lowerA (x : Plan p) : Prop :=
  ∀ i, (1 - sent x i i) * place i + 1 ≤ position x i

private def lowerB (x : Plan p) : Prop :=
  ∀ i, 1 + place i * (1 - sent x i i) ≤ position x i

private theorem lowerIff (x : Plan p) : lowerA x ↔ lowerB x := by
  constructor
  · intro h i
    rw [add_comm, mul_comm]
    exact h i
  · intro h i
    rw [add_comm, mul_comm]
    exact h i

private def anchorA (x : Plan p) : Prop :=
  ∀ i : V p, 0 < i.val →
    1 + history x i - size p * (1 - sent x i i) ≤ position x i ∧
    position x i ≤ 1 + history x i + size p * (1 - sent x i i)

private def anchorB (x : Plan p) : Prop :=
  ∀ i : V p, 2 ≤ i.val + 1 →
    history x i + 1 - size p * (1 - sent x i i) ≤ position x i ∧
    position x i ≤ history x i + 1 + size p * (1 - sent x i i)

private theorem anchorIff (x : Plan p) : anchorA x ↔ anchorB x := by
  constructor
  · intro h i hi
    rw [add_comm (history x i) (1 : ℝ)]
    exact h i (by omega)
  · intro h i hi
    rw [add_comm (1 : ℝ) (history x i)]
    exact h i (by omega)

private def separationA (x : Plan p) : Prop :=
  ∀ i v, v < i →
    1 - size p * (1 - sent x i v) ≤ position x i - position x v

private def separationB (x : Plan p) : Prop :=
  ∀ i v : V p, v.val < i.val → ∀ l,
    position x v + (1 - size p + size p * mark (x.released i v l)) ≤ position x i

private theorem separationIff (x : Plan p) (hr : eventBound x) (hd : rowsOK x) :
    separationA x ↔ separationB x := by
  constructor
  · intro h i v hv l
    have hh := h i v hv
    have hn : 0 ≤ size p := by
      unfold size
      have h0 : (0 : ℝ) ≤ (p.followingCars : ℝ) := by
        exact_mod_cast Nat.zero_le p.followingCars
      linarith only [h0]
    have hm := mul_le_mul_of_nonneg_left (sentPart x i v l) hn
    rw [mul_sub, mul_one] at hh
    linarith only [hh, hm]
  · intro h i v hv
    by_cases hz : ∀ l, x.released i v l = false
    · have he : sent x i v = 0 := by
        unfold sent
        simp [hz, markFalse]
      rw [he, sub_zero, mul_one]
      have hi := (positionBounds x hd i).1
      have hv' := (positionBounds x hd v).2
      linarith only [hi, hv']
    · obtain ⟨l, hl⟩ := not_forall.mp hz
      have ht : x.released i v l = true :=
        Or.resolve_left (boolCases _) hl
      have hh := h i v hv l
      rw [ht, markTrue, mul_one] at hh
      rw [sentOne x hr i v l ht, sub_self, mul_zero]
      linarith only [hh]

private def capacityA (d : Input p) (x : Plan p) : Prop :=
  ∀ i l, (∑ a, if a ≤ i then
    mark (x.lane a l) - (∑ v, mark (x.released a v l)) else 0) ≤ (d.laneCap : ℝ)

private def capacityB (d : Input p) (x : Plan p) : Prop :=
  ∀ i l, (∑ a, if a ≤ i then mark (x.lane a l) else 0) -
    (∑ a, if a ≤ i then ∑ v, mark (x.released a v l) else 0) ≤ (d.laneCap : ℝ)

private theorem capacityIff (d : Input p) (x : Plan p) :
    capacityA d x ↔ capacityB d x := by
  have he : ∀ (i : V p) (l : L p),
      (∑ a, if a ≤ i then
        mark (x.lane a l) - (∑ v, mark (x.released a v l)) else 0) =
      (∑ a, if a ≤ i then mark (x.lane a l) else 0) -
        (∑ a, if a ≤ i then ∑ v, mark (x.released a v l) else 0) := by
    intro i l
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases ha : a ≤ i
    · simp only [if_pos ha]
    · simp only [if_neg ha, sub_zero]
  constructor
  · intro h i l
    rw [← he i l]
    exact h i l
  · intro h i l
    rw [he i l]
    exact h i l

private theorem configBinary (x : Plan p) (i : V p) (j : J p)
    (he : x.configuration i j = ∑ b, ∑ m, mark (x.specification i b m j))
    (hu : x.configuration i j ≤ 1) :
    x.configuration i j = 0 ∨ x.configuration i j = 1 := by
  have hd : discrete (x.configuration i j) := by
    rw [he]
    exact discreteSum _ (fun b => discreteSum _ (fun m => markDiscrete _))
  exact discreteUnit hd hu

private theorem binaryBounds (r : ℝ) (h : r = 0 ∨ r = 1) : 0 ≤ r ∧ r ≤ 1 := by
  rcases h with h | h
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [h]
    exact ⟨zero_le_one, le_rfl⟩

private theorem placementIff (a b c : ℝ) :
    (c ≤ a ∧ c ≤ b ∧ a + b - 1 ≤ c) ↔
    (c ≤ b ∧ c ≤ a ∧ b + a - 1 ≤ c) := by
  rw [add_comm a b]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩,
    fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

private theorem actualEq (d : Input p) (x : Plan p) (v : V p) (w : W p) :
    actual d x v w = level d x v w := by
  unfold actual level
  simp only [scalarSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases ha : a ≤ v
  · simp only [if_pos ha, scalarSum]
  · simp [ha]

private theorem levelNN (d : Input p) (x : Plan p)
    (h : ∀ j w, 0 ≤ d.requirement j w) (v : V p) (w : W p) :
    0 ≤ level d x v w := by
  unfold level
  apply sumNN
  intro a
  by_cases ha : a ≤ v
  · rw [if_pos ha]
    apply sumNN
    intro j
    exact mul_nonneg (h j w)
      (sumNN (fun i => mark (x.placedConfig i a j)) (fun i => markNN _))
  · rw [if_neg ha]

private theorem deviationIff (d : Input p) (x : Plan p) (v : V p) (w : W p) :
    |actual d x v w - place v * average d w| ≤ x.deviation v w ↔
      level d x v w - place v * average d w ≤ x.deviation v w ∧
      place v * average d w - level d x v w ≤ x.deviation v w := by
  rw [actualEq, abs_le]
  constructor
  · intro h
    exact ⟨h.2, by linarith only [h.1]⟩
  · intro h
    exact ⟨by linarith only [h.2], h.1⟩

private def standard (d : Input p) (x : Plan p) : Prop :=
  specs x ∧
  (∀ b m j, (∑ i, mark (x.specification i b m j)) = (d.demand b m j : ℝ)) ∧
  windowA d x ∧
  (∀ i : Fin p.followingCars, 0 ≤ x.bodyChange i ∧ 0 ≤ x.colourChange i ∧
    (∀ b, shell x i.castSucc b - shell x i.succ b ≤ x.bodyChange i) ∧
    (∀ m, paint x i.castSucc m - paint x i.succ m ≤ x.colourChange i)) ∧
  (∀ i, (∑ l, mark (x.lane i l)) = 1 ∧
    (∑ v, mark (x.downstream i v)) = 1) ∧
  (∀ v, (∑ i, mark (x.downstream i v)) = 1) ∧
  orderA x ∧
  noEarly x ∧
  priorityA x ∧
  eventBound x ∧
  carBound x ∧
  lowerA x ∧
  anchorA x ∧
  separationA x ∧
  capacityA d x ∧
  totalLane x ∧
  (∀ i j, x.configuration i j = (∑ b, ∑ m, mark (x.specification i b m j)) ∧
    0 ≤ x.configuration i j ∧ x.configuration i j ≤ 1) ∧
  (∀ i v j, mark (x.placedConfig i v j) ≤ mark (x.downstream i v) ∧
    mark (x.placedConfig i v j) ≤ x.configuration i j ∧
    mark (x.downstream i v) + x.configuration i j - 1 ≤ mark (x.placedConfig i v j)) ∧
  (∀ v w, 0 ≤ x.deviation v w ∧
    |actual d x v w - place v * average d w| ≤ x.deviation v w)

private def reform (d : Input p) (x : Plan p) : Prop :=
  specs x ∧
  (∀ b m j, (∑ i, mark (x.specification i b m j)) = (d.demand b m j : ℝ)) ∧
  (∀ i, 0 ≤ x.bodyChange i) ∧
  (∀ i, 0 ≤ x.colourChange i) ∧
  (∀ i : Fin p.followingCars, ∀ b,
    shell x i.castSucc b - shell x i.succ b ≤ x.bodyChange i) ∧
  (∀ i : Fin p.followingCars, ∀ m,
    paint x i.castSucc m - paint x i.succ m ≤ x.colourChange i) ∧
  windowB d x ∧
  lanesOK x ∧
  rowsOK x ∧
  (∀ v, (∑ i, mark (x.downstream i v)) = 1) ∧
  noEarly x ∧
  eventBound x ∧
  carBound x ∧
  localLane x ∧
  priorityB x ∧
  capacityB d x ∧
  ((∀ i, 1 ≤ position x i ∧ position x i ≤ size p) ∧
   (∀ i, sent x i i = 0 ∨ sent x i i = 1) ∧
   (∀ i, 0 ≤ history x i) ∧
   lowerB x ∧ anchorB x ∧ separationB x ∧ orderB x) ∧
  (∀ i j, x.configuration i j = ∑ b, ∑ m, mark (x.specification i b m j)) ∧
  (∀ i j, x.configuration i j = 0 ∨ x.configuration i j = 1) ∧
  (∀ i v j, mark (x.placedConfig i v j) ≤ x.configuration i j ∧
    mark (x.placedConfig i v j) ≤ mark (x.downstream i v) ∧
    x.configuration i j + mark (x.downstream i v) - 1 ≤ mark (x.placedConfig i v j)) ∧
  ((∀ v w, 0 ≤ level d x v w) ∧
   (∀ v w, level d x v w - place v * average d w ≤ x.deviation v w ∧
     place v * average d w - level d x v w ≤ x.deviation v w)) ∧
  (∀ v w, 0 ≤ x.deviation v w)

private theorem standardIff (d : Input p) (x : Plan p)
    (hreq : ∀ j w, 0 ≤ d.requirement j w) :
    standard d x ↔ reform d x := by
  constructor
  · rintro ⟨hs, hdem, hw, hchange, hassign, hcol, hord, hearly, hpri,
      hevent, hcar, hlow, hanchor, hsep, hcap, htotal, hcfg, hplaced, hdev⟩
    have hl : lanesOK x := fun i => (hassign i).1
    have hr : rowsOK x := fun i => (hassign i).2
    have hlocal : localLane x := (laneIff x hcar).mp htotal
    refine ⟨hs, hdem,
      fun i => (hchange i).1,
      fun i => (hchange i).2.1,
      fun i => (hchange i).2.2.1,
      fun i => (hchange i).2.2.2,
      (windowIff d x hs).mp hw,
      hl, hr, hcol, hearly, hevent, hcar, hlocal,
      (priorityIff x hl hlocal hearly hevent).mp hpri,
      (capacityIff d x).mp hcap,
      ⟨positionBounds x hr, diagonal x hevent, historyNN x,
        (lowerIff x).mp hlow, (anchorIff x).mp hanchor,
        (separationIff x hevent hr).mp hsep, (orderIff x hr).mp hord⟩,
      fun i j => (hcfg i j).1,
      fun i j => configBinary x i j (hcfg i j).1 (hcfg i j).2.2,
      ?_, ⟨levelNN d x hreq, ?_⟩, fun v w => (hdev v w).1⟩
    · intro i v j
      exact (placementIff (mark (x.downstream i v)) (x.configuration i j)
        (mark (x.placedConfig i v j))).mp (hplaced i v j)
    · intro v w
      exact (deviationIff d x v w).mp (hdev v w).2
  · rintro ⟨hs, hdem, hb, hc, hbody, hpaint, hw, hl, hr, hcol,
      hearly, hevent, hcar, hlocal, hpri, hcap,
      ⟨_, _, _, hlow, hanchor, hsep, hord⟩,
      hcfg, hbin, hplaced, ⟨_, hdev⟩, hnonneg⟩
    refine ⟨hs, hdem, (windowIff d x hs).mpr hw,
      fun i => ⟨hb i, hc i, hbody i, hpaint i⟩,
      fun i => ⟨hl i, hr i⟩, hcol, (orderIff x hr).mpr hord,
      hearly, (priorityIff x hl hlocal hearly hevent).mpr hpri,
      hevent, hcar, (lowerIff x).mpr hlow, (anchorIff x).mpr hanchor,
      (separationIff x hevent hr).mpr hsep,
      (capacityIff d x).mpr hcap, (laneIff x hcar).mpr hlocal,
      fun i j => ⟨hcfg i j, binaryBounds _ (hbin i j)⟩, ?_, ?_⟩
    · intro i v j
      exact (placementIff (mark (x.downstream i v)) (x.configuration i j)
        (mark (x.placedConfig i v j))).mpr (hplaced i v j)
    · intro v w
      exact ⟨hnonneg v w, (deviationIff d x v w).mpr (hdev v w)⟩

private theorem submittedIff (d : Input p) (x : Plan p)
    (hd : (model p).accepts d) :
    (submitted p).feasible d x ↔ reform d x := by
  change (∑ b, ∑ m, ∑ j, d.demand b m j) = p.followingCars + 1 ∧
    0 < d.colourLimit ∧ 0 < d.laneCap ∧ (∀ j w, 0 ≤ d.requirement j w) ∧
    0 < d.bodyCost ∧ 0 < d.colourCost ∧ 0 < d.optionCost at hd
  obtain ⟨hsize, hlimit, hcap, hreq, hcost⟩ := hd
  simp only [submitted, sumEqCast, sumLeCast, geSumCast, leSumCast, ifLeCast,
    castSum, castIf, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    normalizeMark, normalizeLT, normalizeLE]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _,
      hs, hdem, hb, hc, hbody, hpaint, hw, _, hl, _, hr, hcol, _,
      hearly, hevent, hcar, hlocal, hpri, hcapacity, hpositions,
      hcfg, hbin, _, hplaced, hlevels, hnonneg⟩
    exact ⟨hs, hdem, hb, hc, hbody, hpaint, hw, hl, hr, hcol,
      hearly, hevent, hcar, hlocal, hpri, hcapacity, hpositions,
      hcfg, hbin, hplaced, hlevels, hnonneg⟩
  · rintro ⟨hs, hdem, hb, hc, hbody, hpaint, hw, hl, hr, hcol,
      hearly, hevent, hcar, hlocal, hpri, hcapacity, hpositions,
      hcfg, hbin, hplaced, hlevels, hnonneg⟩
    refine ⟨hsize.symm, Nat.succ_pos _, hcap, hlimit, hreq, hcost,
      ?_, ?_, ?_, ?_,
      fun i b m j => boolCases (x.specification i b m j),
      hs, hdem, hb, hc, hbody, hpaint, hw,
      fun i l => boolCases (x.lane i l), hl,
      fun i v => boolCases (x.downstream i v), hr, hcol,
      fun i v l => boolCases (x.released i v l),
      hearly, hevent, hcar, hlocal, hpri, hcapacity, hpositions,
      hcfg, hbin, fun i v j => boolCases (x.placedConfig i v j),
      hplaced, hlevels, hnonneg⟩
    · simp
    · simp
    · simp
    · simp

theorem feasibleIff (d : Input p) (x : Plan p) (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have hreq : ∀ j w, 0 ≤ d.requirement j w := hd.2.2.2.1
  change standard d x ↔ (submitted p).feasible d x
  exact (standardIff d x hreq).trans (submittedIff d x hd).symm

theorem costEq (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  exact add_assoc
    (d.bodyCost * ∑ i, x.bodyChange i)
    (d.colourCost * ∑ i, x.colourChange i)
    (d.optionCost * ∑ v, ∑ w, x.deviation v w)

end CarCheck

end

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x, (CarCheck.feasibleIff d x hd).mp hx, rfl, (CarCheck.costEq d x).symm⟩
  · intro d hd x hx
    exact ⟨x, (CarCheck.feasibleIff d x hd).mpr hx, rfl, CarCheck.costEq d x⟩

#print axioms verified
