import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace Proof447

noncomputable section

open BoundaryVariants
open scoped BigOperators

variable {p : Parameter}

def q (d : Input p) (s : Offer p) : ℝ :=
  ∑ j : Fare p, d.chance s j

def r (d : Input p) (s : Offer p) : ℝ :=
  ∑ j : Fare p, d.fare j * d.chance s j

def efficient (d : Input p) (s : Offer p) : Prop :=
  ∀ a : Offer p → ℝ,
    ((∀ u, 0 ≤ a u) ∧ (∑ u, a u) = 1) →
    ¬ (((∑ u, a u * q d u) ≤ q d s ∧
        r d s < (∑ u, a u * r d u)) ∨
       ((∑ u, a u * q d u) < q d s ∧
        r d s ≤ (∑ u, a u * r d u)))

def gain (d : Input p) (b c : ℝ) (s : Offer p) : ℝ :=
  b + d.arrival * (r d s - q d s * (b - c))

abbrev Table := ℕ → ℕ → ℝ

abbrev Grid (p : Parameter) :=
  Fin (p.periods + 1) → Fin (p.seats + 1) → ℝ

abbrev Choices (p : Parameter) :=
  Fin p.periods → Fin p.seats → ℕ

abbrev Pack (p : Parameter) :=
  Plan p × Finset (Offer p) × (ℕ → Offer p) × Choices p × Table

def BasicLaw (d : Input p) : Prop :=
  0 < p.products ∧
  0 ≤ d.arrival ∧ d.arrival ≤ 1 ∧
  (∀ j : Fare p, 0 ≤ d.fare j ∧
    ∀ k : Fare p, j.val ≤ k.val → d.fare k ≤ d.fare j) ∧
  (∀ s : Offer p,
    (∀ j : Fare p, 0 ≤ d.chance s j ∧ d.chance s j ≤ 1 ∧
      (j ∉ s → d.chance s j = 0)) ∧
    0 ≤ d.noPurchase s ∧ d.noPurchase s ≤ 1 ∧
    q d s + d.noPurchase s = 1)

def SumLaw (d : Input p) : Prop :=
  ∀ s : Offer p,
    q d s = (∑ j in s, d.chance s j) ∧
    q d s = 1 - d.noPurchase s ∧
    r d s = (∑ j in s, d.fare j * d.chance s j)

def RangeLaw (d : Input p) : Prop :=
  (∀ s : Offer p,
    0 ≤ q d s ∧ q d s ≤ 1 ∧ 0 ≤ r d s ∧
    ∀ j : Fare p, j.val = 0 → r d s ≤ d.fare j * q d s) ∧
  q d ∅ = 0 ∧ r d ∅ = 0 ∧ d.noPurchase ∅ = 1

def MassLaw (d : Input p) : Prop :=
  ∀ s : Offer p,
    (∑ j : Fare p, d.arrival * d.chance s j) +
      ((1 - d.arrival) + d.arrival * d.noPurchase s) = 1

def Catalog (d : Input p) (A : Finset (Offer p)) : Prop :=
  ∀ s : Offer p, s ∈ A ↔ efficient d s

def SizeLaw (p : Parameter) (A : Finset (Offer p)) : Prop :=
  (∅ : Offer p) ∈ A ∧ 1 ≤ A.card ∧ A.card ≤ 2 ^ p.products

def Enumeration (d : Input p) (A : Finset (Offer p))
    (f : ℕ → Offer p) : Prop :=
  (∀ s : Offer p, s ∈ A ↔ ∃ i : Fin A.card, f i.val = s) ∧
  (∀ i j : Fin A.card, i ≠ j → f i.val ≠ f j.val) ∧
  (∀ i : Fin A.card, i.val.succ < A.card →
    q d (f i.val) ≤ q d (f i.val.succ) ∧
    r d (f i.val) ≤ r d (f i.val.succ)) ∧
  (∀ i : ℕ, A.card ≤ i → f i = ∅)

def SupLaw (d : Input p) : Prop :=
  ∀ z : ℝ, 0 < z →
    let m := sSup {y : ℝ | ∃ s : Offer p,
      s ≠ Finset.univ ∧ y = r d s - z * q d s}
    0 ≤ m ∧
    (∀ s : Offer p, s ≠ Finset.univ → r d s - z * q d s ≤ m) ∧
    (∃ s : Offer p, s ≠ Finset.univ ∧ m = r d s - z * q d s)

def TransitionLaw (d : Input p) (pl : Plan p) : Prop :=
  ∀ (t : Fin p.periods) (k : Fin p.seats),
    let s := pl t k
    let a := fun j : Fare p => d.arrival * d.chance s j
    let b := (1 - d.arrival) + d.arrival * d.noPurchase s
    let c := fun j : Fare p => (t.val, k.val, d.fare j)
    let e := (t.val, k.val.succ, (0 : ℝ))
    (∀ j : Fare p,
      a j = d.arrival * d.chance s j ∧
      (c j).1 = t.val ∧ (c j).2.1 = k.val ∧
      (c j).2.2 = d.fare j) ∧
    b = (1 - d.arrival) + d.arrival * d.noPurchase s ∧
    e.1 = t.val ∧ e.2.1 = k.val.succ ∧ e.2.2 = 0

def EdgeLaw (p : Parameter) (T : Table) : Prop :=
  (∀ t : Fin (p.periods + 1), T t.val 0 = 0) ∧
  (∀ k : Fin (p.seats + 1), T 0 k.val = 0) ∧
  T 0 0 = 0 ∧
  (∀ t k : ℕ, (p.periods < t ∨ p.seats < k) → T t k = 0)

def IndexedCell (d : Input p) (n : ℕ) (f : ℕ → Offer p)
    (j : ℕ) (s : Offer p) (b c v : ℝ) : Prop :=
  let u := fun i : ℕ => gain d b c (f i)
  (∀ i : Fin n, u i.val ≤ v) ∧
  (∃ i : Fin n, v = u i.val) ∧
  j < n ∧ s = f j ∧ v = u j ∧
  (d.arrival = 0 →
    v = b ∧ ∀ i l : Fin n, u l.val ≤ u i.val) ∧
  (∃ i : Fin n, ∀ l : Fin n, u l.val ≤ u i.val)

def StepLaw (d : Input p) (pl : Plan p) (A : Finset (Offer p))
    (f : ℕ → Offer p) (ch : Choices p) (T : Table) : Prop :=
  ∀ (t : Fin p.periods) (k : Fin p.seats),
    IndexedCell d A.card f (ch t k) (pl t k)
      (T t.val k.val.succ) (T t.val k.val)
      (T t.val.succ k.val.succ)

def Within (d : Input p) (t k : ℕ) (v : ℝ) : Prop :=
  0 ≤ v ∧
  ∀ j : Fare p, j.val = 0 →
    v ≤ d.fare j * (↑(min t k) : ℝ)

def BoundLaw (d : Input p) (T : Table) : Prop :=
  ∀ (t : Fin (p.periods + 1)) (k : Fin (p.seats + 1)),
    Within d t.val k.val (T t.val k.val)

def Valid (d : Input p) (x : Pack p) : Prop :=
  BasicLaw d ∧
  SumLaw d ∧
  RangeLaw d ∧
  MassLaw d ∧
  Catalog d x.2.1 ∧
  SizeLaw p x.2.1 ∧
  Enumeration d x.2.1 x.2.2.1 ∧
  SupLaw d ∧
  TransitionLaw d x.1 ∧
  EdgeLaw p x.2.2.2.2 ∧
  StepLaw d x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 ∧
  BoundLaw d x.2.2.2.2

theorem submitted_iff (d : Input p) (x : Pack p) :
    (submitted p).feasible d x ↔ Valid d x := by
  exact Iff.rfl

def Cell (d : Input p) (s : Offer p) (b c v : ℝ) : Prop :=
  efficient d s ∧ v = gain d b c s ∧
  ∀ u : Offer p, efficient d u → gain d b c u ≤ v

def Border (p : Parameter) (V : Grid p) : Prop :=
  (∀ t : Fin (p.periods + 1), V t 0 = 0) ∧
  (∀ k : Fin (p.seats + 1), V 0 k = 0)

def Core (d : Input p) (pl : Plan p) (V : Grid p) : Prop :=
  ∀ (t : Fin p.periods) (k : Fin p.seats),
    Cell d (pl t k) (V t.castSucc k.succ)
      (V t.castSucc k.castSucc) (V t.succ k.succ)

theorem sumCompare {α : Type} [Fintype α]
    (f g : α → ℝ) (h : ∀ i, f i ≤ g i) :
    (∑ i, f i) ≤ ∑ i, g i := by
  classical
  suffices aux : ∀ a : Finset α,
      (∑ i in a, f i) ≤ ∑ i in a, g i from aux Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, le_refl]
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_le_add (h i) ih

theorem sumNN {α : Type} [Fintype α]
    (f : α → ℝ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ ∑ i, f i := by
  simpa only [Finset.sum_const_zero] using
    (sumCompare (fun _ : α => (0 : ℝ)) f h)

theorem scaleSum {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) :
    c * (∑ i, f i) = ∑ i, c * f i := by
  classical
  suffices aux : ∀ a : Finset α,
      c * (∑ i in a, f i) = ∑ i in a, c * f i from aux Finset.univ
  intro a
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, ih]

def unitMass {α : Type} [DecidableEq α] (x y : α) : ℝ :=
  if y = x then 1 else 0

theorem unitNN {α : Type} [DecidableEq α] (x y : α) :
    0 ≤ unitMass x y := by
  by_cases h : y = x
  · rw [unitMass, if_pos h]
    exact zero_le_one
  · simp only [unitMass, if_neg h, le_refl]

theorem unitEval {α : Type} [Fintype α] [DecidableEq α]
    (x : α) (f : α → ℝ) :
    (∑ y, unitMass x y * f y) = f x := by
  rw [Finset.sum_eq_single x]
  · simp [unitMass]
  · intro y hy hne
    rw [unitMass, if_neg hne, zero_mul]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

theorem unitTotal {α : Type} [Fintype α] [DecidableEq α]
    (x : α) : (∑ y, unitMass x y) = 1 := by
  simpa only [mul_one] using unitEval x (fun _ : α => (1 : ℝ))

theorem termLe {α : Type} [Fintype α]
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (x : α) :
    f x ≤ ∑ i, f i := by
  classical
  calc
    f x = ∑ i, unitMass x i * f i := (unitEval x f).symm
    _ ≤ ∑ i, f i := by
      apply sumCompare
      intro i
      by_cases h : i = x
      · simp only [unitMass, if_pos h, one_mul, le_refl]
      · rw [unitMass, if_neg h, zero_mul]
        exact hf i

theorem probability_eq {d : Input p} (hd : accepts d) (s : Offer p) :
    probability d s = q d s := by
  unfold probability q
  apply Finset.sum_subset (Finset.subset_univ s)
  intro j hj hjs
  exact (hd.2.2.2.2.1 s j).2 hjs

theorem revenue_support {d : Input p} (hd : accepts d) (s : Offer p) :
    r d s = ∑ j in s, d.fare j * d.chance s j := by
  unfold r
  symm
  apply Finset.sum_subset (Finset.subset_univ s)
  intro j hj hjs
  rw [(hd.2.2.2.2.1 s j).2 hjs, mul_zero]

theorem income_eq {d : Input p} (hd : accepts d) (s : Offer p) :
    income d s = r d s := by
  calc
    income d s = ∑ j in s, d.fare j * d.chance s j := by
      unfold income
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = r d s := (revenue_support hd s).symm

theorem balance {d : Input p} (hd : accepts d) (s : Offer p) :
    q d s + d.noPurchase s = 1 := by
  rw [← probability_eq hd]
  exact (hd.2.2.2.2.2 s).2

theorem qNN {d : Input p} (hd : accepts d) (s : Offer p) :
    0 ≤ q d s := by
  exact sumNN (d.chance s) (fun j => (hd.2.2.2.2.1 s j).1)

theorem qLE {d : Input p} (hd : accepts d) (s : Offer p) :
    q d s ≤ 1 := by
  calc
    q d s ≤ q d s + d.noPurchase s :=
      le_add_of_nonneg_right (hd.2.2.2.2.2 s).1
    _ = 1 := balance hd s

theorem noPurchaseLE {d : Input p} (hd : accepts d) (s : Offer p) :
    d.noPurchase s ≤ 1 := by
  calc
    d.noPurchase s ≤ q d s + d.noPurchase s :=
      le_add_of_nonneg_left (qNN hd s)
    _ = 1 := balance hd s

theorem chanceLE {d : Input p} (hd : accepts d)
    (s : Offer p) (j : Fare p) :
    d.chance s j ≤ 1 := by
  have h : d.chance s j ≤ q d s :=
    termLe (d.chance s) (fun i => (hd.2.2.2.2.1 s i).1) j
  exact le_trans h (qLE hd s)

theorem rNN {d : Input p} (hd : accepts d) (s : Offer p) :
    0 ≤ r d s := by
  unfold r
  apply sumNN
  intro j
  exact mul_nonneg (hd.1 j) (hd.2.2.2.2.1 s j).1

theorem rLE {d : Input p} (hd : accepts d)
    (s : Offer p) (j : Fare p) (hj : j.val = 0) :
    r d s ≤ d.fare j * q d s := by
  unfold q r
  rw [scaleSum]
  apply sumCompare
  intro i
  have hji : j ≤ i := by
    change j.val ≤ i.val
    rw [hj]
    exact Nat.zero_le _
  exact mul_le_mul_of_nonneg_right (hd.2.1 j i hji)
    (hd.2.2.2.2.1 s i).1

theorem qEmpty {d : Input p} (hd : accepts d) :
    q d ∅ = 0 := by
  rw [← probability_eq hd]
  simp only [probability, Finset.sum_empty]

theorem rEmpty {d : Input p} (hd : accepts d) :
    r d ∅ = 0 := by
  rw [← income_eq hd]
  simp only [income, Finset.sum_empty]

theorem basic_law {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) : BasicLaw d := by
  refine ⟨hp, hd.2.2.1, hd.2.2.2.1, ?_, ?_⟩
  · intro j
    refine ⟨hd.1 j, ?_⟩
    intro k hjk
    exact hd.2.1 j k hjk
  · intro s
    refine ⟨?_, (hd.2.2.2.2.2 s).1, noPurchaseLE hd s, balance hd s⟩
    intro j
    exact ⟨(hd.2.2.2.2.1 s j).1, chanceLE hd s j,
      (hd.2.2.2.2.1 s j).2⟩

theorem sum_law {d : Input p} (hd : accepts d) : SumLaw d := by
  intro s
  exact ⟨(probability_eq hd s).symm,
    eq_sub_iff_add_eq.mpr (balance hd s), revenue_support hd s⟩

theorem range_law {d : Input p} (hd : accepts d) : RangeLaw d := by
  refine ⟨?_, qEmpty hd, rEmpty hd, ?_⟩
  · intro s
    exact ⟨qNN hd s, qLE hd s, rNN hd s, rLE hd s⟩
  · have h := balance hd ∅
    rw [qEmpty hd, zero_add] at h
    exact h

theorem mass_law {d : Input p} (hd : accepts d) : MassLaw d := by
  intro s
  rw [← scaleSum d.arrival (d.chance s)]
  change d.arrival * q d s +
    ((1 - d.arrival) + d.arrival * d.noPurchase s) = 1
  rw [(sum_law hd s).2.1]
  ring

theorem transition_law (d : Input p) (pl : Plan p) :
    TransitionLaw d pl := by
  intro t k
  exact ⟨fun j => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem nd_iff {d : Input p} (hd : accepts d) (s : Offer p) :
    nondominated d s ↔ efficient d s := by
  unfold nondominated
  simp only [probability_eq hd, income_eq hd]
  constructor
  · intro h a ha hbad
    exact h ⟨a, ha.1, ha.2, hbad⟩
  · intro h hn
    obtain ⟨a, ha, ht, hbad⟩ := hn
    exact h a ⟨ha, ht⟩ hbad

theorem gain_eq {d : Input p} (hd : accepts d)
    (b c : ℝ) (s : Offer p) :
    offerValue d b c s = gain d b c s := by
  unfold offerValue gain
  rw [income_eq hd, probability_eq hd, add_comm]

theorem emptyEfficient {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) : efficient d ∅ := by
  intro a ha hbad
  let j : Fare p := ⟨0, hp⟩
  have hq : 0 ≤ ∑ s, a s * q d s := by
    apply sumNN
    intro s
    exact mul_nonneg (ha.1 s) (qNN hd s)
  have hr : (∑ s, a s * r d s) ≤
      d.fare j * (∑ s, a s * q d s) := by
    rw [scaleSum]
    apply sumCompare
    intro s
    calc
      a s * r d s ≤ a s * (d.fare j * q d s) :=
        mul_le_mul_of_nonneg_left (rLE hd s j rfl) (ha.1 s)
      _ = d.fare j * (a s * q d s) := mul_left_comm _ _ _
  rw [qEmpty hd, rEmpty hd] at hbad
  rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz := le_antisymm h1 hq
    rw [hz, mul_zero] at hr
    exact (not_lt_of_ge hr) h2
  · exact (not_lt_of_ge hq) h1

-- A point mass rules out decreasing income along the probability ordering.
theorem incomeOrdered {d : Input p} {s u : Offer p}
    (hu : efficient d u) (h : q d s ≤ q d u) :
    r d s ≤ r d u := by
  classical
  apply le_of_not_gt
  intro hbad
  have hn := hu (unitMass s) ⟨unitNN s, unitTotal s⟩
  rw [unitEval s (q d), unitEval s (r d)] at hn
  exact hn (Or.inl ⟨h, hbad⟩)

theorem catalog_size {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) {A : Finset (Offer p)} (ha : Catalog d A) :
    SizeLaw p A := by
  have he : (∅ : Offer p) ∈ A :=
    (ha ∅).mpr (emptyEfficient hp hd)
  have hc : 0 < A.card := Finset.card_pos.mpr ⟨∅, he⟩
  refine ⟨he, hc, ?_⟩
  have hsub : A ⊆ (Finset.univ : Finset (Fin p.products)).powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_univ s)
  calc
    A.card ≤ (Finset.univ : Finset (Fin p.products)).powerset.card :=
      Finset.card_le_card hsub
    _ = 2 ^ p.products := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

theorem maxOn {α : Type} (w : α → ℝ) (a : Finset α) :
    a.Nonempty → ∃ x ∈ a, ∀ y ∈ a, w y ≤ w x := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rintro ⟨x, hx⟩
    exact False.elim ((Finset.not_mem_empty x) hx)
  | @insert x a hx ih =>
    intro hn
    by_cases ha : a.Nonempty
    · obtain ⟨y, hy, hmax⟩ := ih ha
      rcases le_total (w x) (w y) with hxy | hyx
      · refine ⟨y, Finset.mem_insert.mpr (Or.inr hy), ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with he | hm
        · rw [he]
          exact hxy
        · exact hmax z hm
      · refine ⟨x, Finset.mem_insert.mpr (Or.inl rfl), ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with he | hm
        · exact le_of_eq (congrArg w he)
        · exact le_trans (hmax z hm) hyx
    · refine ⟨x, Finset.mem_insert.mpr (Or.inl rfl), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hm
      · exact le_of_eq (congrArg w he)
      · exact False.elim (ha ⟨z, hm⟩)

theorem sup_law {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) : SupLaw d := by
  classical
  intro z hz
  let a : Finset (Offer p) :=
    (Finset.univ : Finset (Offer p)).erase (Finset.univ : Offer p)
  let w : Offer p → ℝ := fun s => r d s - z * q d s
  have hm : ∀ s : Offer p, s ∈ a ↔ s ≠ Finset.univ := by
    intro s
    constructor
    · intro hs
      exact (Finset.mem_erase.mp hs).1
    · intro hs
      exact Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩
  have he : (∅ : Offer p) ≠ Finset.univ := by
    intro h
    let j : Fare p := ⟨0, hp⟩
    have hj : j ∈ (∅ : Offer p) := by
      rw [h]
      exact Finset.mem_univ j
    exact (Finset.not_mem_empty j) hj
  obtain ⟨u, hu, hmax⟩ := maxOn w a ⟨∅, (hm ∅).mpr he⟩
  let S : Set ℝ := {y : ℝ | ∃ s : Offer p,
    s ≠ Finset.univ ∧ y = w s}
  have hmem : w u ∈ S := ⟨u, (hm u).mp hu, rfl⟩
  have hub : ∀ y ∈ S, y ≤ w u := by
    rintro y ⟨s, hs, hys⟩
    rw [hys]
    exact hmax s ((hm s).mpr hs)
  have heq : sSup S = w u := by
    apply le_antisymm
    · exact csSup_le ⟨w u, hmem⟩ hub
    · exact le_csSup ⟨w u, hub⟩ hmem
  change 0 ≤ sSup S ∧
    (∀ s : Offer p, s ≠ Finset.univ → w s ≤ sSup S) ∧
    (∃ s : Offer p, s ≠ Finset.univ ∧ sSup S = w s)
  rw [heq]
  refine ⟨?_, fun s hs => hmax s ((hm s).mpr hs),
    u, (hm u).mp hu, rfl⟩
  have hzero : w ∅ = 0 := by
    simp only [w, qEmpty hd, rEmpty hd, mul_zero, sub_zero]
  exact le_trans (le_of_eq hzero.symm) (hmax ∅ ((hm ∅).mpr he))

def prepend {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | Nat.succ i => f i

def SortedList (d : Input p) (A : Finset (Offer p)) (n : ℕ)
    (f : ℕ → Offer p) : Prop :=
  (∀ s : Offer p, s ∈ A ↔ ∃ i : ℕ, i < n ∧ f i = s) ∧
  (∀ i j : ℕ, i < n → j < n → f i = f j → i = j) ∧
  (∀ i : ℕ, i.succ < n → q d (f i) ≤ q d (f i.succ)) ∧
  (∀ i : ℕ, n ≤ i → f i = ∅)

theorem buildSorted (d : Input p) (n : ℕ) (A : Finset (Offer p)) :
    A.card = n → ∃ f : ℕ → Offer p, SortedList d A n f := by
  classical
  induction n generalizing A with
  | zero =>
    intro hc
    have he : A = ∅ := Finset.card_eq_zero.mp hc
    subst A
    refine ⟨fun _ => ∅, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro s
      constructor
      · intro hs
        exact False.elim ((Finset.not_mem_empty s) hs)
      · rintro ⟨i, hi, hfi⟩
        exact False.elim ((Nat.not_lt_zero i) hi)
    · intro i j hi hj heq
      exact False.elim ((Nat.not_lt_zero i) hi)
    · intro i hi
      exact False.elim ((Nat.not_lt_zero i.succ) hi)
  | succ n ih =>
    intro hc
    have hn : A.Nonempty := by
      apply Finset.card_pos.mp
      rw [hc]
      exact Nat.succ_pos n
    obtain ⟨x, hx, hmin⟩ :=
      maxOn (fun s => -q d s) A hn
    have hc' : (A.erase x).card = n := by
      simpa only [hc, Nat.succ_sub_one] using
        (Finset.card_erase_of_mem hx)
    obtain ⟨f, hcov, hinj, hinc, hend⟩ := ih (A.erase x) hc'
    have hmem : ∀ i : ℕ, i < n → f i ≠ x ∧ f i ∈ A := by
      intro i hi
      exact Finset.mem_erase.mp ((hcov (f i)).mpr ⟨i, hi, rfl⟩)
    refine ⟨prepend x f, ?_, ?_, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        by_cases he : s = x
        · exact ⟨0, Nat.succ_pos n, he.symm⟩
        · obtain ⟨i, hi, hfi⟩ :=
            (hcov s).mp (Finset.mem_erase.mpr ⟨he, hs⟩)
          exact ⟨i.succ, Nat.succ_lt_succ hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        rw [← hfi]
        cases i with
        | zero => exact hx
        | succ i => exact (hmem i (Nat.lt_of_succ_lt_succ hi)).2
    · intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          exact False.elim
            ((hmem j (Nat.lt_of_succ_lt_succ hj)).1 heq.symm)
      | succ i =>
        cases j with
        | zero =>
          exact False.elim
            ((hmem i (Nat.lt_of_succ_lt_succ hi)).1 heq)
        | succ j =>
          exact congrArg Nat.succ
            (hinj i j (Nat.lt_of_succ_lt_succ hi)
              (Nat.lt_of_succ_lt_succ hj) heq)
    · intro i hi
      cases i with
      | zero =>
        have h0 : 0 < n := Nat.lt_of_succ_lt_succ hi
        have h := hmin (f 0) (hmem 0 h0).2
        exact neg_le_neg_iff.mp h
      | succ i =>
        exact hinc i (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      cases i with
      | zero =>
        exact False.elim ((Nat.not_lt_zero n) hi)
      | succ i =>
        exact hend i (Nat.le_of_succ_le_succ hi)

theorem buildEnumeration (d : Input p) (A : Finset (Offer p))
    (ha : Catalog d A) :
    ∃ f : ℕ → Offer p, Enumeration d A f := by
  obtain ⟨f, hcov, hinj, hinc, hend⟩ := buildSorted d A.card A rfl
  refine ⟨f, ?_, ?_, ?_, hend⟩
  · intro s
    constructor
    · intro hs
      obtain ⟨i, hi, he⟩ := (hcov s).mp hs
      exact ⟨⟨i, hi⟩, he⟩
    · rintro ⟨i, he⟩
      exact (hcov s).mpr ⟨i.val, i.isLt, he⟩
  · intro i j hij he
    exact hij (Fin.ext (hinj i.val j.val i.isLt j.isLt he))
  · intro i hi
    have hq := hinc i.val hi
    have hm : f i.val.succ ∈ A :=
      (hcov (f i.val.succ)).mpr ⟨i.val.succ, hi, rfl⟩
    exact ⟨hq, incomeOrdered ((ha _).mp hm) hq⟩

theorem allZero {n : ℕ} (f : Fin (n + 1) → ℝ)
    (h0 : f 0 = 0) (hs : ∀ i : Fin n, f i.succ = 0) :
    ∀ i, f i = 0 := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact h0
  · exact hs

theorem reference_iff {d : Input p} (hd : accepts d)
    (x : Raw p) :
    (WholeReference.model p).feasible d x ↔
      Border p x.revenue ∧ Core d x.chosen x.revenue := by
  change
    (x.revenue 0 0 = 0 ∧
      (∀ t : Fin p.periods, x.revenue t.succ 0 = 0) ∧
      (∀ k : Fin p.seats, x.revenue 0 k.succ = 0) ∧
      ∀ (t : Fin p.periods) (k : Fin p.seats),
        nondominated d (x.chosen t k) ∧
        x.revenue t.succ k.succ =
          offerValue d (x.revenue t.castSucc k.succ)
            (x.revenue t.castSucc k.castSucc) (x.chosen t k) ∧
        ∀ s : Offer p, nondominated d s →
          offerValue d (x.revenue t.castSucc k.succ)
            (x.revenue t.castSucc k.castSucc) s ≤
            x.revenue t.succ k.succ) ↔ _
  simp only [nd_iff hd, gain_eq hd]
  constructor
  · rintro ⟨h0, ht, hk, hc⟩
    refine ⟨⟨?_, ?_⟩, hc⟩
    · exact allZero (fun t => x.revenue t 0) h0 ht
    · exact allZero (fun k => x.revenue 0 k) h0 hk
  · rintro ⟨hb, hc⟩
    exact ⟨hb.1 0, fun t => hb.1 t.succ, fun k => hb.2 k.succ, hc⟩

theorem gain_zero_arrival {d : Input p} (hz : d.arrival = 0)
    (b c : ℝ) (s : Offer p) :
    gain d b c s = b := by
  simp only [gain, hz, zero_mul, add_zero]

theorem gain_empty {d : Input p} (hd : accepts d) (b c : ℝ) :
    gain d b c ∅ = b := by
  simp only [gain, qEmpty hd, rEmpty hd, zero_mul, sub_zero,
    mul_zero, add_zero]

theorem liftCell {d : Input p} {A : Finset (Offer p)}
    {f : ℕ → Offer p} (ha : Catalog d A) (hf : Enumeration d A f)
    {s : Offer p} {b c v : ℝ} (h : Cell d s b c v) :
    ∃ j : ℕ, IndexedCell d A.card f j s b c v := by
  obtain ⟨i, hi⟩ := (hf.1 s).mp ((ha s).mpr h.1)
  have hall : ∀ l : Fin A.card, gain d b c (f l.val) ≤ v := by
    intro l
    have hm : f l.val ∈ A := (hf.1 _).mpr ⟨l, rfl⟩
    exact h.2.2 _ ((ha _).mp hm)
  have hv : v = gain d b c (f i.val) := by
    rw [hi]
    exact h.2.1
  refine ⟨i.val, hall, ⟨i, hv⟩, i.isLt, hi.symm, hv, ?_, ?_⟩
  · intro hz
    refine ⟨hv.trans (gain_zero_arrival hz b c (f i.val)), ?_⟩
    intro j l
    exact le_of_eq ((gain_zero_arrival hz b c (f l.val)).trans
      (gain_zero_arrival hz b c (f j.val)).symm)
  · refine ⟨i, ?_⟩
    intro l
    exact le_trans (hall l) (le_of_eq hv)

theorem readCell {d : Input p} {A : Finset (Offer p)}
    {f : ℕ → Offer p} (ha : Catalog d A) (hf : Enumeration d A f)
    {j : ℕ} {s : Offer p} {b c v : ℝ}
    (h : IndexedCell d A.card f j s b c v) :
    Cell d s b c v := by
  obtain ⟨hall, hex, hj, hs, hv, hz, hmax⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact (ha s).mp ((hf.1 s).mpr ⟨⟨j, hj⟩, hs.symm⟩)
  · rw [hs]
    exact hv
  · intro u hu
    obtain ⟨i, hi⟩ := (hf.1 u).mp ((ha u).mpr hu)
    rw [← hi]
    exact hall i

def crop (p : Parameter) (T : Table) : Grid p :=
  fun t k => T t.val k.val

def extend (p : Parameter) (V : Grid p) : Table :=
  fun t k =>
    if ht : t < p.periods + 1 then
      if hk : k < p.seats + 1 then V ⟨t, ht⟩ ⟨k, hk⟩
      else 0
    else 0

theorem extendAt (p : Parameter) (V : Grid p)
    (t : Fin (p.periods + 1)) (k : Fin (p.seats + 1)) :
    extend p V t.val k.val = V t k := by
  unfold extend
  rw [dif_pos t.isLt, dif_pos k.isLt]

theorem crop_extend (p : Parameter) (V : Grid p) :
    crop p (extend p V) = V := by
  funext t k
  exact extendAt p V t k

theorem makeEdges (p : Parameter) (V : Grid p) (hb : Border p V) :
    EdgeLaw p (extend p V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (extendAt p V t 0).trans (hb.1 t)
  · intro k
    exact (extendAt p V 0 k).trans (hb.2 k)
  · exact (extendAt p V 0 0).trans (hb.1 0)
  · intro t k hout
    unfold extend
    rcases hout with ht | hk
    · have hn : ¬ t < p.periods + 1 := not_lt_of_ge ht
      rw [dif_neg hn]
    · have hn : ¬ k < p.seats + 1 := not_lt_of_ge hk
      by_cases ht : t < p.periods + 1
      · rw [dif_pos ht, dif_neg hn]
      · rw [dif_neg ht]

theorem crop_border (p : Parameter) (T : Table) (he : EdgeLaw p T) :
    Border p (crop p T) := by
  exact ⟨he.1, he.2.1⟩

theorem liftChoice {d : Input p} {pl : Plan p}
    {A : Finset (Offer p)} {f : ℕ → Offer p} {T : Table}
    (ha : Catalog d A) (hf : Enumeration d A f)
    (hc : Core d pl (crop p T)) :
    ∃ ch : Choices p, StepLaw d pl A f ch T := by
  classical
  have each : ∀ (t : Fin p.periods) (k : Fin p.seats),
      ∃ i : ℕ, IndexedCell d A.card f i (pl t k)
        (T t.val k.val.succ) (T t.val k.val)
        (T t.val.succ k.val.succ) := by
    intro t k
    exact liftCell ha hf (hc t k)
  let ch : Choices p := fun t k => Classical.choose (each t k)
  refine ⟨ch, ?_⟩
  intro t k
  exact Classical.choose_spec (each t k)

theorem readChoice {d : Input p} {pl : Plan p}
    {A : Finset (Offer p)} {f : ℕ → Offer p}
    {ch : Choices p} {T : Table}
    (ha : Catalog d A) (hf : Enumeration d A f)
    (hs : StepLaw d pl A f ch T) :
    Core d pl (crop p T) := by
  intro t k
  exact readCell ha hf (hs t k)

theorem succMin (t k : ℕ) :
    min t.succ k.succ = (min t k).succ := by
  rcases le_total t k with h | h
  · rw [min_eq_left (Nat.succ_le_succ h), min_eq_left h]
  · rw [min_eq_right (Nat.succ_le_succ h), min_eq_right h]

theorem zeroWithin {d : Input p} (hd : accepts d) (t k : ℕ) :
    Within d t k 0 := by
  refine ⟨le_refl _, ?_⟩
  intro j hj
  exact mul_nonneg (hd.1 j) (Nat.cast_nonneg _)

-- The revenue cap follows by mixing a no-sale value and a sale value plus the top fare.
theorem gainUpper {d : Input p} (hd : accepts d)
    (s : Offer p) (t k : ℕ) (b c : ℝ)
    (j : Fare p) (hj : j.val = 0)
    (hb : b ≤ d.fare j * (↑(min t k.succ) : ℝ))
    (hc : c ≤ d.fare j * (↑(min t k) : ℝ)) :
    gain d b c s ≤ d.fare j * (↑(min t.succ k.succ) : ℝ) := by
  let B : ℝ := d.fare j * (↑(min t.succ k.succ) : ℝ)
  have hmin : min t k.succ ≤ min t.succ k.succ := by
    apply le_min
    · exact le_trans (min_le_left _ _) (Nat.le_succ _)
    · exact min_le_right _ _
  have hcast : (↑(min t k.succ) : ℝ) ≤
      (↑(min t.succ k.succ) : ℝ) := Nat.cast_le.mpr hmin
  have hb' : b ≤ B :=
    le_trans hb (mul_le_mul_of_nonneg_left hcast (hd.1 j))
  have hc' : c + d.fare j ≤ B := by
    calc
      c + d.fare j ≤
          d.fare j * (↑(min t k) : ℝ) + d.fare j :=
        add_le_add hc (le_refl _)
      _ = B := by
        change _ = d.fare j * (↑(min t.succ k.succ) : ℝ)
        rw [succMin t k, Nat.cast_succ, mul_add, mul_one]
  have hpos : 0 ≤ d.arrival * q d s :=
    mul_nonneg hd.2.2.1 (qNN hd s)
  have hone : d.arrival * q d s ≤ 1 := by
    calc
      d.arrival * q d s ≤ 1 * q d s :=
        mul_le_mul_of_nonneg_right hd.2.2.2.1 (qNN hd s)
      _ ≤ 1 := by
        rw [one_mul]
        exact qLE hd s
  have hneg : 0 ≤ 1 - d.arrival * q d s :=
    sub_nonneg.mpr hone
  change gain d b c s ≤ B
  calc
    gain d b c s ≤
        b + d.arrival * (d.fare j * q d s - q d s * (b - c)) := by
      unfold gain
      exact add_le_add (le_refl b)
        (mul_le_mul_of_nonneg_left
          (sub_le_sub (rLE hd s j hj) (le_refl _)) hd.2.2.1)
    _ = (1 - d.arrival * q d s) * b +
        (d.arrival * q d s) * (c + d.fare j) := by ring
    _ ≤ (1 - d.arrival * q d s) * B +
        (d.arrival * q d s) * B :=
      add_le_add (mul_le_mul_of_nonneg_left hb' hneg)
        (mul_le_mul_of_nonneg_left hc' hpos)
    _ = B := by ring

theorem advance {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) (t k : ℕ) {s : Offer p} {b c v : ℝ}
    (hb : Within d t k.succ b) (hc : Within d t k c)
    (h : Cell d s b c v) :
    Within d t.succ k.succ v := by
  constructor
  · have hn := h.2.2 ∅ (emptyEfficient hp hd)
    rw [gain_empty hd] at hn
    exact le_trans hb.1 hn
  · intro j hj
    rw [h.2.1]
    exact gainUpper hd s t k b c j hj (hb.2 j hj) (hc.2 j hj)

theorem gridBound {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) {pl : Plan p} {V : Grid p}
    (hb : Border p V) (hg : Core d pl V) :
    ∀ (t : Fin (p.periods + 1)) (k : Fin (p.seats + 1)),
      Within d t.val k.val (V t k) := by
  have row : ∀ (n : ℕ) (hn : n < p.periods + 1)
      (k : Fin (p.seats + 1)),
      Within d n k.val (V ⟨n, hn⟩ k) := by
    intro n
    induction n with
    | zero =>
      intro hn k
      change Within d 0 k.val (V 0 k)
      rw [hb.2 k]
      exact zeroWithin hd 0 k.val
    | succ n ih =>
      intro hn k
      let t : Fin p.periods := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      have prev : ∀ l : Fin (p.seats + 1),
          Within d t.val l.val (V t.castSucc l) :=
        ih t.castSucc.isLt
      rcases k with ⟨j, hj⟩
      cases j with
      | zero =>
        change Within d n.succ 0 (V t.succ 0)
        rw [hb.1 t.succ]
        exact zeroWithin hd n.succ 0
      | succ j =>
        let l : Fin p.seats := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        exact advance hp hd t.val l.val
          (prev l.succ) (prev l.castSucc) (hg t l)
  intro t k
  exact row t.val t.isLt k

theorem bound_law {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) {pl : Plan p} {T : Table}
    (he : EdgeLaw p T) (hc : Core d pl (crop p T)) :
    BoundLaw d T := by
  exact gridBound hp hd (crop_border p T he) hc

theorem makeValid {d : Input p} (hp : 0 < p.products)
    (hd : accepts d) (pl : Plan p) (T : Table)
    (he : EdgeLaw p T) (hc : Core d pl (crop p T)) :
    ∃ x : Pack p, Valid d x ∧ x.1 = pl ∧ x.2.2.2.2 = T := by
  classical
  let A : Finset (Offer p) :=
    (Finset.univ : Finset (Offer p)).filter (efficient d)
  have ha : Catalog d A := by
    intro s
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨f, hf⟩ := buildEnumeration d A ha
  obtain ⟨ch, hch⟩ := liftChoice ha hf hc
  let x : Pack p := (pl, A, f, ch, T)
  have hv : Valid d x := by
    exact ⟨basic_law hp hd, sum_law hd, range_law hd, mass_law hd,
      ha, catalog_size hp hd ha, hf, sup_law hp hd,
      transition_law d pl, he, hch, bound_law hp hd he hc⟩
  exact ⟨x, hv, rfl, rfl⟩

theorem forward (d : Input p) (hd : 0 < p.products ∧ accepts d)
    (x : Raw p) (hx : (WholeReference.model p).feasible d x) :
    PlanGraph.Reachable (submitted p) d x.chosen
      (x.revenue (Fin.last p.periods) (Fin.last p.seats)) := by
  obtain ⟨hb, hc⟩ := (reference_iff hd.2 x).mp hx
  let T : Table := extend p x.revenue
  have he : EdgeLaw p T := makeEdges p x.revenue hb
  have hg : Core d x.chosen (crop p T) := by
    change Core d x.chosen (crop p (extend p x.revenue))
    rw [crop_extend]
    exact hc
  obtain ⟨y, hy, hplan, htable⟩ :=
    makeValid hd.1 hd.2 x.chosen T he hg
  refine ⟨y, (submitted_iff d y).mpr hy, hplan, ?_⟩
  change y.2.2.2.2 p.periods p.seats =
    x.revenue (Fin.last p.periods) (Fin.last p.seats)
  rw [htable]
  exact extendAt p x.revenue (Fin.last p.periods) (Fin.last p.seats)

theorem backward (d : Input p) (hd : 0 < p.products ∧ accepts d)
    (x : Pack p) (hx : (submitted p).feasible d x) :
    PlanGraph.Reachable (WholeReference.model p) d x.1
      (x.2.2.2.2 p.periods p.seats) := by
  have hv := (submitted_iff d x).mp hx
  obtain ⟨hbasic, hsum, hrange, hmass, ha, hsize, hf,
    hsup, htransition, he, hs, hbound⟩ := hv
  let y : Raw p := ⟨x.1, crop p x.2.2.2.2⟩
  have hy : (WholeReference.model p).feasible d y := by
    apply (reference_iff hd.2 y).mpr
    exact ⟨crop_border p x.2.2.2.2 he, readChoice ha hf hs⟩
  exact ⟨y, hy, rfl, rfl⟩

end

end Proof447

theorem verified : ∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p)
      (_root_.submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact Proof447.forward (p := p) d hd x hx
  · intro d hd x hx
    exact Proof447.backward (p := p) d hd x hx

#print axioms verified
