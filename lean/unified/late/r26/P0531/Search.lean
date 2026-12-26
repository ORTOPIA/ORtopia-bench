import Mathlib.Analysis.SpecificLimits.Basic



import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Tactic.Linarith
namespace Audit531
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
abbrev T := Set.Ici (0:ℝ)
abbrev Path := {w : T → ℝ // Continuous w}
def coord (t : ℝ) (w : Path) := w.val ⟨max t 0, show (0:ℝ) ≤ max t 0 from le_max_right t 0⟩
def past (s : ℝ) : MeasurableSpace Path :=
  ⨆ t : Set.Icc 0 s, MeasurableSpace.comap (coord t.val) inferInstance
def brownian (P : Measure Path) (m v : ℝ) :=
  0 ≤ v ∧ IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, coord 0 w = 0) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set Path, MeasurableSet[past s] A →
    ∀ B : Set ℝ, MeasurableSet B →
    P (A ∩ {w | coord t w - coord s w ∈ B}) =
    P A * gaussianReal ((t-s)*m) (Real.toNNReal ((t-s)*v)) B
abbrev Control := ℝ → Path → ℝ
def adapted (u : Control) := ∀ t : ℝ, 0 ≤ t → Measurable[past t] (u t)
def cumulative (u : Control) := ∀ w : Path, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ u s w ∧ u s w ≤ u t w
structure Partition where
  n : ℕ
  atTime : ℕ → ℝ
  zero : atTime 0 = 0
  mono : Monotone atTime
def sumAfter (r : ℝ) (u : Control) (w : Path) (b : Partition) :=
  ∑ i ∈ Finset.range b.n, ENNReal.ofReal
    (Real.exp (-r*b.atTime (i+1)) * (u (b.atTime (i+1)) w - u (b.atTime i) w))
-- Right endpoint lower sums over all partitions and finite horizons.
def amount (r : ℝ) (u : Control) (w : Path) :=
  ENNReal.ofReal (u 0 w) + ⨆ b : Partition, sumAfter r u w b
def policy (P : Measure Path) (r : ℝ) (u v : Control) :=
  adapted u ∧ adapted v ∧ cumulative u ∧ cumulative v ∧
  (∫⁻ w, amount r u w + amount r v w ∂P) < ⊤
def before (u : Control) (s : ℝ) (w : Path) := if s < 0 then 0 else u s w
def stock (X : ℝ → ℝ) (l : ℝ) (u v : Control) (w : Path) (t : ℝ) :=
  if t = 0 then X 0 - v 0 w else X t + before u (t-l) w - v t w + coord t w
def pipeline (X : ℝ → ℝ) (l : ℝ) (u v : Control) (w : Path) (t a : ℝ) :=
  let j := min a l
  if t = 0 then X j - v 0 w + (if l ≤ j then u 0 w else 0)
  else X (t+j) + before u (t+j-l) w - v t w + coord t w
def value (X h : ℝ → ℝ) (l r ku kv : ℝ) (u v : Control) (P : Measure Path) :=
  ∫ w, (∫ t in Ici (0:ℝ), Real.exp (-r*t) * h (stock X l u v w t)) +
    ku * (amount r u w).toReal + kv * (amount r v w).toReal ∂P
theorem actual (X : ℝ → ℝ) (l : ℝ) (hl : 0 < l) (u v : Control) (w : Path) (t : ℝ) :
    pipeline X l u v w t 0 = stock X l u v w t := by
  simp [pipeline, stock, min_eq_left hl.le, not_le_of_gt hl]
theorem origin (r a : ℝ) (w : Path) :
    amount r (fun _ _ => a) w = ENNReal.ofReal a := by
  simp [amount,sumAfter]
theorem arrives (X : ℝ → ℝ) (l : ℝ) (hl : 0 < l) (u v : Control) (w : Path) :
    stock X l u v w 0 = X 0 - v 0 w ∧
    stock X l u v w l = X l + u 0 w - v l w + coord l w ∧
    (∀ t, 0 < t → t < l → stock X l u v w t = X t - v t w + coord t w) := by
  refine ⟨by simp [stock],by simp [stock,hl.ne',before],?_⟩
  intro t ht he
  simp [stock, ht.ne', before, sub_neg.mpr he]
#print axioms actual
#print axioms origin
#print axioms arrives
end
end Audit531

namespace Audit531
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
def increment (u : Control) (w : Path) (b : Partition) (i : ℕ) :=
  u (b.atTime (i+1)) w - u (b.atTime i) w
def lower (r : ℝ) (u : Control) (w : Path) (b : Partition) :=
  ∑ i in Finset.range b.n, Real.exp (-r*b.atTime (i+1)) * increment u w b i
def upper (r : ℝ) (u : Control) (w : Path) (b : Partition) :=
  ∑ i in Finset.range b.n, Real.exp (-r*b.atTime i) * increment u w b i

theorem realLower (r : ℝ) (u : Control) (hu : cumulative u) (w : Path) (b : Partition) :
    sumAfter r u w b = ENNReal.ofReal (lower r u w b) := by
  unfold sumAfter lower increment
  symm
  apply ENNReal.ofReal_sum_of_nonneg
  intro i _
  have ht : 0 ≤ b.atTime i := b.zero ▸ b.mono (Nat.zero_le i)
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    (hu w _ _ ht (b.mono (Nat.le_succ i))).2)

theorem discountBound (r s t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ t) :
    Real.exp (-r*s) - Real.exp (-r*t) ≤ r*(t-s) := by
  have he : Real.exp (-r*s) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hs)
  have h0 : 0 ≤ r*(t-s) := mul_nonneg hr (sub_nonneg.mpr ht)
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-r*t - -r*s))
    (Real.exp_pos (-r*s)).le
  rw [← Real.exp_add,show -r*s + (-r*t - -r*s) = -r*t by ring] at hi
  nlinarith [mul_le_mul_of_nonneg_right he h0]

theorem squeezeSums (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (b : Partition) (δ : ℝ)
    (mesh : ∀ i < b.n, b.atTime (i+1) - b.atTime i ≤ δ) :
    0 ≤ upper r u w b - lower r u w b ∧ upper r u w b - lower r u w b ≤
      r*δ*(u (b.atTime b.n) w - u 0 w) := by
  have nonneg (i : ℕ) : 0 ≤ b.atTime i := b.zero ▸ b.mono (Nat.zero_le i)
  have hinc (i : ℕ) : 0 ≤ increment u w b i :=
    sub_nonneg.mpr (hu w _ _ (nonneg i) (b.mono (Nat.le_succ i))).2
  have telescopes : (∑ i in Finset.range b.n, increment u w b i) =
      u (b.atTime b.n) w - u 0 w := by
    simpa [increment,b.zero] using Finset.sum_range_sub (fun i => u (b.atTime i) w) b.n
  unfold upper lower
  rw [← Finset.sum_sub_distrib,← telescopes,Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    rw [←sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (b.mono (Nat.le_succ i)) (neg_nonpos.mpr hr)))) (hinc i)
  · apply Finset.sum_le_sum
    intro i hi
    rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ (hinc i)
    refine (discountBound r _ _ hr (nonneg i) (b.mono (Nat.le_succ i))).trans ?_
    exact mul_le_mul_of_nonneg_left (mesh i (Finset.mem_range.mp hi)) hr

theorem tail (X : ℝ → ℝ) (l : ℝ) (u v : Control) (w : Path) (t a : ℝ) (ha : l ≤ a) :
    pipeline X l u v w t a = pipeline X l u v w t l := by
  simp [pipeline,min_eq_right ha]
theorem pipelineCost (X h : ℝ → ℝ) (l r ku kv : ℝ) (hl : 0 < l)
    (u v : Control) (P : Measure Path) :
    value X h l r ku kv u v P =
    ∫ w, (∫ t in Ici (0:ℝ), Real.exp (-r*t) * h (pipeline X l u v w t 0)) +
      ku * (amount r u w).toReal + kv * (amount r v w).toReal ∂P := by
  simp only [value,actual X l hl]
#print axioms realLower
#print axioms discountBound
#print axioms squeezeSums
#print axioms tail
#print axioms pipelineCost
end
end Audit531
namespace Audit531
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
def overlap (x y a b : ℝ) := (min y b - min x b) - (min y a - min x a)
theorem ovPos {x y a b : ℝ} (h : x ≤ y) (g : a ≤ b) : 0 ≤ overlap x y a b := by
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith
theorem ovSymm (x y a b : ℝ) : overlap x y a b = overlap a b x y := by
  unfold overlap
  rw [min_comm y b,min_comm x b,min_comm y a,min_comm x a]
  ring
theorem addOverlap (x y : ℝ) (z : ℕ → ℝ) (n : ℕ) (h : z 0 ≤ x) (h' : x ≤ y) :
    (∑ j in Finset.range n, overlap x y (z j) (z (j+1))) =
    min y (z n) - min x (z n) := by
  unfold overlap
  rw [Finset.sum_range_sub (fun i => min y (z i) - min x (z i)) n]
  simp only [min_eq_right h,min_eq_right (h.trans h'),sub_self,sub_zero]

theorem cross (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (a b : Partition) (he : a.atTime a.n ≤ b.atTime b.n) :
    lower r u w a ≤ upper r u w b := by
  let z (p : Partition) (i : ℕ) := u (p.atTime i) w
  have nn (p : Partition) (i : ℕ) : 0 ≤ p.atTime i := p.zero ▸ p.mono (Nat.zero_le i)
  have mono (p : Partition) : Monotone (z p) := fun i j h =>
    (hu w _ _ (nn p i) (p.mono h)).2
  have same (p q : Partition) (i : ℕ) : z p 0 ≤ z q i :=
    (hu w _ _ (nn p 0) (by rw [p.zero]; exact nn q i)).2
  let M (i j : ℕ) := overlap (z a i) (z a (i+1)) (z b j) (z b (j+1))
  have row (i : ℕ) (hi : i ∈ Finset.range a.n) :
      (∑ j in Finset.range b.n, M i j) = increment u w a i := by
    have h : z a (i+1) ≤ z b b.n :=
      (hu w _ _ (nn a _) ((a.mono (show i+1 ≤ a.n from Finset.mem_range.mp hi)).trans he)).2
    have g := mono a (Nat.le_succ i)
    dsimp only [M]
    rw [addOverlap _ _ _ _ (same b a i) g,min_eq_left h,min_eq_left (g.trans h)]
    rfl
  have col (j : ℕ) : (∑ i in Finset.range a.n, M i j) ≤ increment u w b j := by
    have g := mono b (Nat.le_succ j)
    dsimp only [M]
    simp_rw [fun i => ovSymm (z a i) (z a (i+1)) (z b j) (z b (j+1))]
    rw [addOverlap _ _ _ _ (same a b j) g]
    change _ ≤ z b (j+1) - z b j
    simp only [min_def]
    split_ifs <;> linarith
  have cell (i j : ℕ) :
      Real.exp (-r*a.atTime (i+1))*M i j ≤ Real.exp (-r*b.atTime j)*M i j := by
    rcases le_total (b.atTime j) (a.atTime (i+1)) with h|h
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hr)))
        (ovPos (mono a (Nat.le_succ i)) (mono b (Nat.le_succ j)))
    · have h0 : z a (i+1) ≤ z b j := (hu w _ _ (nn a _) h).2
      have h1 := (mono a (Nat.le_succ i)).trans h0
      have g := mono b (Nat.le_succ j)
      simp only [M,overlap,min_eq_left h0,min_eq_left h1,min_eq_left (h0.trans g),
        min_eq_left (h1.trans g),sub_self,mul_zero,le_refl]
  calc
    lower r u w a = ∑ i in Finset.range a.n, ∑ j in Finset.range b.n,
        Real.exp (-r*a.atTime (i+1))*M i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.mul_sum,row i hi]
    _ ≤ ∑ i in Finset.range a.n, ∑ j in Finset.range b.n,
        Real.exp (-r*b.atTime j)*M i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cell i j
    _ ≤ upper r u w b := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (col j) (Real.exp_pos _).le

def finiteAmount (r : ℝ) (u : Control) (w : Path) (T : ℝ) :=
  ⨆ b : Partition, ⨆ (_ : b.atTime b.n ≤ T), sumAfter r u w b

theorem finiteSandwich (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (a : Partition) :
    ENNReal.ofReal (lower r u w a) ≤ finiteAmount r u w (a.atTime a.n) ∧
    finiteAmount r u w (a.atTime a.n) ≤ ENNReal.ofReal (upper r u w a) := by
  constructor
  · rw [← realLower r u hu]
    exact le_iSup_of_le a (le_iSup_of_le le_rfl le_rfl)
  · apply iSup_le
    intro b
    apply iSup_le
    intro he
    rw [realLower r u hu]
    exact ENNReal.ofReal_le_ofReal (cross r hr u hu w b a he)

theorem infiniteHorizon (r : ℝ) (u : Control) (w : Path) :
    Tendsto (fun T => ENNReal.ofReal (u 0 w) + finiteAmount r u w T)
      atTop (nhds (amount r u w)) := by
  have mono : Monotone (finiteAmount r u w) := by
    intro t t' h
    refine iSup_le fun b => iSup_le fun hb => ?_
    exact le_iSup_of_le b (le_iSup_of_le (hb.trans h) le_rfl)
  have eq : (⨆ T, finiteAmount r u w T) = ⨆ b : Partition, sumAfter r u w b := by
    apply le_antisymm
    · exact iSup_le fun T => iSup_le fun b => iSup_le fun _ => le_iSup _ b
    · exact iSup_le fun b => le_iSup_of_le (b.atTime b.n)
        (le_iSup_of_le b (le_iSup_of_le le_rfl le_rfl))
  unfold amount
  rw [←eq]
  exact tendsto_const_nhds.add (tendsto_atTop_iSup mono)
#print axioms cross
#print axioms finiteSandwich
#print axioms infiniteHorizon
end
end Audit531
namespace Audit531
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
def profile (l : ℝ) (X : ℝ → ℝ) :=
  MonotoneOn X (Ici 0) ∧ (∀ a, 0 ≤ a → ContinuousWithinAt X (Ici a) a) ∧
  (∀ a, 0 < a → ∃ y, Tendsto X (nhdsWithin a (Iio a)) (nhds y)) ∧
  ∀ a, l ≤ a → X a = X l

theorem entireInitial (l : ℝ) (X : ℝ → ℝ) (hx : profile l X) (u v : Control) (w : Path)
    (a : ℝ) :
    pipeline X l u v w 0 a = X a - v 0 w + if l ≤ a then u 0 w else 0 := by
  rcases le_or_lt l a with h|h
  · simp [pipeline,min_eq_right h,h,hx.2.2.2 a h]
  · simp [pipeline,min_eq_left h.le,h.not_le]

def tagged (r : ℝ) (u : Control) (w : Path) (b : Partition) (q : ℕ → ℝ) :=
  ∑ i in Finset.range b.n, Real.exp (-r*q i) * increment u w b i
theorem errorBound (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (b : Partition) (δ : ℝ) (q : ℕ → ℝ)
    (mesh : ∀ i < b.n, b.atTime (i+1) - b.atTime i ≤ δ)
    (hq : ∀ i < b.n, q i ∈ Icc (b.atTime i) (b.atTime (i+1))) :
    |(finiteAmount r u w (b.atTime b.n)).toReal - tagged r u w b q| ≤
      r*δ*(u (b.atTime b.n) w - u 0 w) := by
  have h := finiteSandwich r hr u hu w b
  have nn (i : ℕ) : 0 ≤ increment u w b i := by
    have h0 : 0 ≤ b.atTime i := b.zero ▸ b.mono (Nat.zero_le i)
    exact sub_nonneg.mpr (hu w _ _ h0 (b.mono (Nat.le_succ i))).2
  have posL : 0 ≤ lower r u w b := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.exp_pos _).le (nn i)
  have posU : 0 ≤ upper r u w b := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.exp_pos _).le (nn i)
  have f := ne_of_lt (h.2.trans_lt ENNReal.ofReal_lt_top)
  have l := ENNReal.toReal_mono f h.1
  have g := ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2
  rw [ENNReal.toReal_ofReal posL] at l
  rw [ENNReal.toReal_ofReal posU] at g
  have lo : lower r u w b ≤ tagged r u w b q := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
       (hq i (Finset.mem_range.mp hi)).2 (neg_nonpos.mpr hr))) (nn i)
  have up : tagged r u w b q ≤ upper r u w b := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
       (hq i (Finset.mem_range.mp hi)).1 (neg_nonpos.mpr hr))) (nn i)
  have e := (squeezeSums r hr u hu w b δ mesh).2
  rw [abs_le]
  constructor <;> linarith
#print axioms entireInitial
#print axioms errorBound
end
end Audit531
namespace Audit531
noncomputable section
open MeasureTheory Set Filter
theorem stieltjes (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (T : ℝ) (b : ℕ → Partition) (δ : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (endpt : ∀ n, (b n).atTime (b n).n = T)
    (mesh : ∀ n, ∀ i < (b n).n, (b n).atTime (i+1) - (b n).atTime i ≤ δ n)
    (hq : ∀ n, ∀ i < (b n).n, q n i ∈ Icc ((b n).atTime i) ((b n).atTime (i+1)))
    (fine : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => tagged r u w (b n) (q n)) atTop
      (nhds (finiteAmount r u w T).toReal) := by
  have lim : Tendsto (fun n => r*δ n*(u T w-u 0 w)) atTop (nhds 0) := by
    simpa only [mul_zero,zero_mul] using
      (fine.const_mul r).mul_const (u T w-u 0 w)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  have e := errorBound r hr u hu w (b n) (δ n) (q n) (mesh n) (hq n)
  rw [endpt n] at e
  rw [dist_comm,Real.dist_eq]
  exact e.trans_lt hn
#print axioms stieltjes
end
end Audit531
namespace Audit531
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
def width (t : ℝ) (n : ℕ) := t / ((n:ℝ)+1)
def regular (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : Partition where
  n := n+1
  atTime i := (i:ℝ)*width t n
  zero := by simp
  mono := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
      (div_nonneg ht (by positivity))

theorem finalTime (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (regular t ht n).atTime (regular t ht n).n = t := by
  simp only [regular,width,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel₀ _ (by positivity)

-- The integral is specified independently by *every* vanishing-mesh sequence.
-- Regular right-endpoint partitions certify the universal quantifier is not empty.
def RS (r : ℝ) (u : Control) (w : Path) (t : ℝ) (x : ℝ≥0∞) :=
  x ≠ ⊤ ∧ ∀ (p : ℕ → Partition) (d : ℕ → ℝ) (q : ℕ → ℕ → ℝ),
    (∀ n, (p n).atTime (p n).n = t) →
    (∀ n, ∀ i < (p n).n, (p n).atTime (i+1) - (p n).atTime i ≤ d n) →
    (∀ n, ∀ i < (p n).n, q n i ∈ Icc ((p n).atTime i) ((p n).atTime (i+1))) →
    Tendsto d atTop (nhds 0) →
    Tendsto (fun n => tagged r u w (p n) (q n)) atTop (nhds x.toReal)

theorem uniqueRS (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (w : Path) (t : ℝ) (ht : 0 ≤ t) (x : ℝ≥0∞) :
    RS r u w t x ↔ x = finiteAmount r u w t := by
  let p := regular t ht
  have fin := (finiteSandwich r hr u hu w (p 0)).2.trans_lt ENNReal.ofReal_lt_top
  rw [show (p 0).atTime (p 0).n = t from finalTime t ht 0] at fin
  constructor
  · rintro ⟨hx,ha⟩
    let q (n i : ℕ) := (p n).atTime (i+1)
    have mesh (n : ℕ) (i : ℕ) (_ : i < (p n).n) :
        (p n).atTime (i+1) - (p n).atTime i ≤ width t n := by
      simp only [p,regular,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)
    have hq (n : ℕ) (i : ℕ) (_ : i < (p n).n) :
        q n i ∈ Icc ((p n).atTime i) ((p n).atTime (i+1)) :=
      ⟨(p n).mono (Nat.le_succ i),le_rfl⟩
    have fine : Tendsto (width t) atTop (nhds 0) := by
      simpa only [width,mul_one_div,mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    have e := tendsto_nhds_unique (ha p (width t) q (finalTime t ht) mesh hq fine)
      (stieltjes r hr u hu w t p (width t) q (finalTime t ht) mesh hq fine)
    exact (ENNReal.toReal_eq_toReal_iff' hx fin.ne).mp e
  · rintro rfl
    exact ⟨fin.ne,stieltjes r hr u hu w t⟩

def actualBill (r : ℝ) (u : Control) (x : Path → ℝ≥0∞) :=
  ∀ w, ∃ v : ℝ → ℝ≥0∞, (∀ t, 0 ≤ t → RS r u w t (v t)) ∧
    Tendsto (fun t => ENNReal.ofReal (u 0 w) + v t) atTop (nhds (x w))
theorem infiniteBill (r : ℝ) (hr : 0 ≤ r) (u : Control) (hu : cumulative u)
    (x : Path → ℝ≥0∞) : actualBill r u x ↔ x = amount r u := by
  constructor
  · intro h
    funext w
    obtain ⟨v,hv,hl⟩ := h w
    apply tendsto_nhds_unique hl
    apply (infiniteHorizon r u w).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [(uniqueRS _ hr _ hu _ t ht _).mp (hv _ ht)]
  · rintro rfl w
    exact ⟨finiteAmount r u w,fun t ht => (uniqueRS _ hr _ hu w t ht _).mpr rfl,
      infiniteHorizon r u w⟩

def reference (X h : ℝ → ℝ) (l r ku kv : ℝ) (P : Measure Path) (u v : Control) (c : ℝ) :=
  adapted u ∧ adapted v ∧ cumulative u ∧ cumulative v ∧
  ∃ x y, actualBill r u x ∧ actualBill r v y ∧
    (∫⁻ w, x w + y w ∂P) < ⊤ ∧
    (∫ w, (∫ t in Ici (0:ℝ), Real.exp (-r*t) * h (pipeline X l u v w t 0)) +
      ku*(x w).toReal + kv*(y w).toReal ∂P) = c

theorem allOrders (X h : ℝ → ℝ) (l r ku kv : ℝ) (hl : 0 < l) (hr : 0 < r)
    (P : Measure Path) (u v : Control) (c : ℝ) :
    reference X h l r ku kv P u v c ↔
      policy P r u v ∧ value X h l r ku kv u v P = c := by
  rw [pipelineCost X h l r ku kv hl]
  constructor
  · rintro ⟨a,b,g,j,x,y,hx,hy,hf,he⟩
    rw [(infiniteBill _ hr.le _ g _).mp hx,(infiniteBill _ hr.le _ j _).mp hy] at hf he
    exact ⟨⟨a,b,g,j,hf⟩,he⟩
  · rintro ⟨⟨a,b,g,j,hf⟩,he⟩
    exact ⟨a,b,g,j,_,_,(infiniteBill _ hr.le _ g _).mpr rfl,
      (infiniteBill _ hr.le _ j _).mpr rfl,hf,he⟩
#print axioms finalTime
#print axioms uniqueRS
#print axioms infiniteBill
#print axioms allOrders
end
end Audit531
namespace Audit531
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
-- Pass the unintegrated discounted holding costs and both (possibly infinite)
-- quantities to the evaluator. Its codomain need not be a real-valued total
-- function: e.g. a graph in EReal with no entry at undefined sums.
variable {V : Type}
def original26 (X h : ℝ → ℝ) (l r : ℝ) (P : Measure Path)
    (evaluate : (Path → ℝ → ℝ) → (Path → ℝ≥0∞) → (Path → ℝ≥0∞) → V → Prop)
    (u v : Control) (z : V) :=
  adapted u ∧ adapted v ∧ cumulative u ∧ cumulative v ∧
    ∃ a b, actualBill r u a ∧ actualBill r v b ∧ (∫⁻ w, a w + b w ∂P) < ⊤ ∧
      evaluate (fun w t => Real.exp (-r*t) * h (pipeline X l u v w t 0)) a b z
def raw26 (X h : ℝ → ℝ) (l r : ℝ) (P : Measure Path)
    (evaluate : (Path → ℝ → ℝ) → (Path → ℝ≥0∞) → (Path → ℝ≥0∞) → V → Prop)
    (u v : Control) (z : V) :=
  policy P r u v ∧ evaluate (fun w t => Real.exp (-r*t) * h (stock X l u v w t))
    (amount r u) (amount r v) z
theorem fullGraph26 (X h : ℝ → ℝ) (l r : ℝ) (hl : 0 < l) (hr : 0 < r)
    (P : Measure Path)
    (ev : (Path → ℝ → ℝ) → (Path → ℝ≥0∞) → (Path → ℝ≥0∞) → V → Prop) :
    original26 X h l r P ev = raw26 X h l r P ev := by
  funext u v z
  apply propext
  simp only [original26,raw26,actual X l hl]
  constructor
  · rintro ⟨hu,hv,cu,cv,a,b,ha,hb,hf,he⟩
    rw [(infiniteBill r hr.le u cu a).mp ha,(infiniteBill r hr.le v cv b).mp hb] at hf he
    exact ⟨⟨hu,hv,cu,cv,hf⟩,he⟩
  · rintro ⟨⟨hu,hv,cu,cv,hf⟩,he⟩
    exact ⟨hu,hv,cu,cv,_,_,(infiniteBill r hr.le u cu _).mpr rfl,
      (infiniteBill r hr.le v cv _).mpr rfl,hf,he⟩

theorem anyInf26 [CompleteLattice V] (X h : ℝ → ℝ) (l r : ℝ) (hl : 0 < l)
    (hr : 0 < r) (P : Measure Path)
    (ev : (Path → ℝ → ℝ) → (Path → ℝ≥0∞) → (Path → ℝ≥0∞) → V → Prop) :
    sInf {z | ∃ u v, original26 X h l r P ev u v z} =
    sInf {z | ∃ u v, raw26 X h l r P ev u v z} := by
  rw [fullGraph26 X h l r hl hr P ev]
theorem initialJump26 (u : Control) (w : Path) :
    (∀ t < 0, before u t w = 0) ∧ before u 0 w - 0 = u 0 w := by
  exact ⟨fun _ ht => if_pos ht,by simp [before]⟩
#print axioms fullGraph26
#print axioms anyInf26
#print axioms initialJump26
end
end Audit531