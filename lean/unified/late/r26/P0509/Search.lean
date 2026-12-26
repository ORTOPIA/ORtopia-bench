import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Card
set_option autoImplicit false
noncomputable section
namespace Search509
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- count, law: the clock counts half-open [a,b) and includes non-buyers.
structure Stream where
  times : Set ℝ
  nn : times ⊆ Ici 0
  finite : ∀ t, (times ∩ Ico 0 t).Finite
def ticks (w : Stream) (t : ℝ) := (w.finite t).toFinset
def N (w : Stream) (t : ℝ) := (ticks w t).card
def observed (t : ℝ) := MeasurableSpace.generateFrom
  {A : Set Stream | ∃ s ∈ Icc (0:ℝ) t, ∃ k : ℕ, A = {w | N w s = k}}
instance : MeasurableSpace Stream := MeasurableSpace.generateFrom
  {A : Set Stream | ∃ s ∈ Ici (0:ℝ), ∃ k : ℕ, A = {w | N w s = k}}
def mass (x : ℝ) (k : ℕ) := Real.exp (-x)*x^k/(Nat.factorial k : ℝ)
def poisson (P : Measure Stream) (r : ℝ) :=
  IsProbabilityMeasure P ∧ 0 ≤ r ∧
  (r = 0 → ∀ᵐ w ∂P, w.times = ∅) ∧
  ∀ (n : ℕ) (a b : Fin n → ℝ) (k : Fin n → ℕ),
   (∀ i, 0 ≤ a i ∧ a i < b i) →
   (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    (P {w | ∀ i, N w (b i)-N w (a i) = k i}).toReal =
      ∏ i, mass (r*(b i-a i)) (k i)

-- predictable, policies, admissible.
def pred := MeasurableSpace.generateFrom
  {A : Set (ℝ × Stream) |
    (∃ B, MeasurableSet[observed 0] B ∧ A = ({0} : Set ℝ) ×ˢ B) ∨
    (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ ∃ B, MeasurableSet[observed s] B ∧ A = Ioc s t ×ˢ B)}
def twin {α : Type} (x y : α) : MeasurableSpace α where
  MeasurableSet' A := x ∈ A ↔ y ∈ A
  measurableSet_empty := Iff.rfl
  measurableSet_compl := fun _ h => not_congr h
  measurableSet_iUnion := by
    intro A h
    simp only [mem_iUnion]
    exact exists_congr h

theorem sameObs (a b : Stream) (t : ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) t, N a s = N b s) :
    observed t ≤ twin a b := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨s,hs,k,rfl⟩
  change N a s = k ↔ N b s = k
  rw [h s hs]

theorem samePred (a b : Stream) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc (0:ℝ) t, N a s = N b s) :
    pred ≤ twin (t,a) (t,b) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨B,m,rfl⟩|⟨s,u,_,_,B,m,rfl⟩)
  · change (t ∈ ({0} : Set ℝ) ∧ a ∈ B) ↔ (t ∈ ({0} : Set ℝ) ∧ b ∈ B)
    have hm : a ∈ B ↔ b ∈ B :=
      sameObs a b 0 (fun r hr => h r ⟨hr.1,hr.2.trans ht⟩) _ m
    exact and_congr Iff.rfl hm
  · change (t ∈ Ioc s u ∧ a ∈ B) ↔ (t ∈ Ioc s u ∧ b ∈ B)
    by_cases hh : t ∈ Ioc s u
    · have hm : a ∈ B ↔ b ∈ B :=
        sameObs a b s (fun r hr => h r ⟨hr.1,hr.2.trans hh.1.le⟩) _ m
      exact and_congr Iff.rfl hm
    · simp [hh]

abbrev Process := ℝ × Stream → ℝ
theorem quote (p : Process) (hp : Measurable[pred] p) (a b : Stream)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ s ∈ Icc (0:ℝ) t, N a s = N b s) :
    p (t,a) = p (t,b) := by
  have hm : (t,a) ∈ p ⁻¹' {p (t,a)} ↔ (t,b) ∈ p ⁻¹' {p (t,a)} :=
    samePred a b t ht h _ (hp (measurableSet_singleton _))
  exact (show p (t,b) = p (t,a) from hm.mp rfl).symm

-- duration, response, payment, work, jump, revenue, rate.
structure Station where
  utility : ℝ → ℝ
  waitCost : ℝ → ℝ
  cap : ℝ
  topPrice : ℝ
  duration : ℝ → ℝ
  chosen : ∀ q ∈ Icc (0:ℝ) topPrice, duration q ∈ Icc (0:ℝ) cap ∧
    ∀ x ∈ Icc (0:ℝ) cap, utility x-q*x ≤ utility (duration q)-q*duration q
def D (d : Station) (w q : ℝ) :=
  if d.waitCost w ≤ d.utility (d.duration q) - q*d.duration q then d.duration q else 0
def work (d : Station) (p W : Process) :=
  Measurable[pred] p ∧ ∀ t : ℝ, 0 ≤ t →
    Measurable[observed t] (fun w => W (t,w)) ∧ ∀ w,
      p (t,w) ∈ Icc (0:ℝ) d.topPrice ∧ W (t,w) =
      (∑ u in ticks w t, D d (W (u,w)) (p (u,w))) -
      ∫ s in Ico 0 t, if 0 < W (s,w) then (1:ℝ) else 0
def after (d : Station) (p W : Process) (t : ℝ) (w : Stream) :=
  W (t,w) + if t ∈ w.times then D d (W (t,w)) (p (t,w)) else 0
def revenue (d : Station) (p W : Process) (t : ℝ) (w : Stream) :=
  ∑ u in ticks w t, p (u,w)*D d (W (u,w)) (p (u,w))
def rate (d : Station) (P : Measure Stream) (p W : Process) :=
  liminf (fun t : ℝ => (∫ w, revenue d p W t w ∂P)/t) atTop

theorem zeroRate (d : Station) (P : Measure Stream) (hp : poisson P 0)
    (p W : Process) (t : ℝ) : (∫ w, revenue d p W t w ∂P) = 0 := by
  have h : ∀ᵐ w ∂P, revenue d p W t w = 0 := by
    apply (hp.2.2.1 rfl).mono
    intro w hw
    have ht : ticks w t = ∅ := by ext u; simp [ticks,hw]
    simp [revenue,ht]
  exact (integral_congr_ae (g := fun _ => (0:ℝ)) h).trans (integral_zero _ _)
#print axioms samePred
#print axioms quote
#print axioms zeroRate
end Search509
end

noncomputable section
namespace Search509
open MeasureTheory Set Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

def B (d : Station) (w q : ℝ) :=
  d.utility (d.duration q) - q*d.duration q - d.waitCost w
def J (d : Station) (w q : ℝ) : ℝ := if 0 ≤ B d w q then 1 else 0
def outsideChoice (d : Station) (w q : ℝ) := max 0 (B d w q)
def payment (d : Station) (w q : ℝ) := J d w q * (q*d.duration q)
structure Boundary (d : Station) where
  L : ℝ
  Γ : ℝ → ℝ
  pos : 0 < L
  cutoff : d.waitCost L = d.utility d.cap
  larger : StrictMonoOn d.waitCost (Ici 0)
  increasing : MonotoneOn d.utility (Icc 0 d.cap)
  free : d.duration 0 = d.cap
  threshold : ∀ w ∈ Icc 0 L,
    IsGreatest {q | q ∈ Icc 0 d.topPrice ∧ 0 ≤ B d w q} (Γ w)
  equality : ∀ w ∈ Icc 0 L, B d w (Γ w) = 0
  endpoints : Γ 0 = d.topPrice ∧ Γ L = 0

theorem surplusOrder (d : Station) (w : ℝ) :
    AntitoneOn (B d w) (Icc 0 d.topPrice) := by
  intro q hq r hr hqr
  have h := (d.chosen q hq).2 _ (d.chosen r hr).1
  have hm := mul_le_mul_of_nonneg_right hqr (d.chosen r hr).1.1
  unfold B
  linarith
theorem admission (d : Station) (b : Boundary d) {w q : ℝ}
    (hw : 0 ≤ w) (hq : q ∈ Icc 0 d.topPrice) :
    0 ≤ B d w q ↔ w ≤ b.L ∧ q ≤ b.Γ w := by
  constructor
  · intro h
    have hu := (d.chosen q hq).1
    have hd := b.increasing hu (show d.cap ∈ Icc 0 d.cap from ⟨hu.1.trans hu.2,le_rfl⟩) hu.2
    have hL : w ≤ b.L := by
      by_contra he
      have hi := b.larger (show b.L ∈ Ici (0:ℝ) from b.pos.le) hw (lt_of_not_ge he)
      unfold B at h
      linarith [mul_nonneg hq.1 hu.1,b.cutoff]
    exact ⟨hL,(b.threshold w ⟨hw,hL⟩).2 ⟨hq,h⟩⟩
  rintro ⟨hl,hq'⟩
  have ht := (b.threshold w ⟨hw,hl⟩).1
  exact ht.2.trans (surplusOrder d w hq ht.1 hq')
theorem fullAtLimit (d : Station) (b : Boundary d) : D d b.L 0 = d.cap := by
  simp [D,b.free,b.cutoff]
theorem pays (d : Station) (w q : ℝ) : payment d w q = q * D d w q := by
  unfold payment J B D
  simp only [sub_nonneg]
  split <;> simp

def boundaryRevenue (d : Station) (b : Boundary d) (p W : Process) (t : ℝ) (w : Stream) :=
  ∑ s in ticks w t, if W (s,w) ≤ b.L ∧ p (s,w) ≤ b.Γ (W (s,w))
    then p (s,w) * d.duration (p (s,w)) else 0
def regularWork (d : Station) (b : Boundary d) (p W : Process) :=
  work d p W ∧ ∀ t : ℝ, 0 ≤ t → ∀ w, W (t,w) ∈ Icc 0 (b.L + d.cap) ∧
    W (t,w) ≤ after d p W t w ∧ after d p W t w ≤ b.L+d.cap ∧
    Tendsto (fun s => W (s,w)) (𝓝[>] t) (𝓝 (after d p W t w)) ∧
    (0 < t → Tendsto (fun s => W (s,w)) (𝓝[<] t) (𝓝 (W (t,w))))
theorem revenueBridge (d : Station) (b : Boundary d) (p W : Process)
    (h : regularWork d b p W) : boundaryRevenue d b p W = revenue d p W := by
  funext t w
  apply Finset.sum_congr rfl
  intro s hs
  have hz : 0 ≤ s := (show s ∈ w.times ∩ Ico 0 t from (w.finite t).mem_toFinset.mp hs).2.1
  have ha := admission d b (h.2 s hz w).1.1 ((h.1.2 s hz).2 w).1
  unfold B at ha
  simp only [sub_nonneg] at ha
  unfold D
  simp only [ha]
  split <;> simp

def thresholdRate (d : Station) (b : Boundary d) (P : Measure Stream) (p W : Process) :=
  liminf (fun t : ℝ => (∫ w, boundaryRevenue d b p W t w ∂P)/t) atTop
def best (d : Station) (b : Boundary d) (P : Measure Stream) :=
  sSup {v | ∃ p W, regularWork d b p W ∧ rate d P p W = v}
theorem bestBridge (d : Station) (b : Boundary d) (P : Measure Stream) :
    best d b P = sSup {v | ∃ p W, regularWork d b p W ∧ thresholdRate d b P p W = v} := by
  have hr (p W : Process) (h : regularWork d b p W) :
      thresholdRate d b P p W = rate d P p W := by
    unfold thresholdRate rate
    rw [revenueBridge d b p W h]
  apply congrArg sSup
  ext v
  constructor
  · rintro ⟨p,W,h,rfl⟩
    exact ⟨p,W,h,hr p W h⟩
  rintro ⟨p,W,h,rfl⟩
  exact ⟨p,W,h,(hr p W h).symm⟩

#print axioms admission
#print axioms fullAtLimit
#print axioms pays
#print axioms revenueBridge
#print axioms bestBridge
end Search509
end


noncomputable section
namespace Search509
open MeasureTheory Set Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
variable (d : Station) (b : Boundary d)
def admitted (w q : ℝ) :=
  if w ≤ b.L ∧ q ≤ b.Γ w then d.duration q else 0
theorem sameDuration {w q : ℝ} (hw : 0 ≤ w) (hq : q ∈ Icc 0 d.topPrice) :
    D d w q = admitted d b w q := by
  have h := admission d b hw hq
  simp only [B,sub_nonneg] at h
  simp only [D,admitted,h]

def envelope (p W : Process) := Measurable[pred] p ∧
  ∀ t : ℝ, 0 ≤ t → Measurable[observed t] (fun w => W (t,w)) ∧
    ∀ w, p (t,w) ∈ Icc 0 d.topPrice ∧ 0 ≤ W (t,w)
def addition (A : ℝ → ℝ → ℝ) (p W : Process) (t : ℝ) (w : Stream) :=
  W (t,w) + if t ∈ w.times then A (W (t,w)) (p (t,w)) else 0
def cycle (A : ℝ → ℝ → ℝ) (p W : Process) :=
  ∀ t : ℝ, 0 ≤ t → ∀ w,
    W (t,w) = (∑ u in ticks w t, A (W (u,w)) (p (u,w))) -
      ∫ s in Ico 0 t, if 0 < W (s,w) then (1:ℝ) else 0
def dynamics (A : ℝ → ℝ → ℝ) (p W : Process) :=
  envelope d p W ∧ cycle A p W ∧ ∀ t : ℝ, 0 ≤ t → ∀ w,
    W (t,w) ≤ addition A p W t w ∧ addition A p W t w ≤ b.L+d.cap ∧
    Tendsto (fun s => W (s,w)) (𝓝[>] t) (𝓝 (addition A p W t w)) ∧
    (0 < t → Tendsto (fun s => W (s,w)) (𝓝[<] t) (𝓝 (W (t,w))))
theorem dynamicsExchange (p W : Process) :
    dynamics d b (D d) p W ↔ dynamics d b (admitted d b) p W := by
  unfold dynamics
  apply and_congr_right
  intro he
  have hh (s : ℝ) (hs : 0 ≤ s) (w : Stream) :
      D d (W (s,w)) (p (s,w)) = admitted d b (W (s,w)) (p (s,w)) :=
    sameDuration d b (((he.2 s hs).2 w).2) (((he.2 s hs).2 w).1)
  constructor
  · rintro ⟨hc,ha⟩
    constructor
    · intro t ht w
      rw [hc t ht w]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      exact hh s ((w.finite t).mem_toFinset.mp hs).2.1 w
    intro t ht w
    simpa only [addition,hh t ht w] using ha t ht w
  rintro ⟨hc,ha⟩
  constructor
  · intro t ht w
    rw [hc t ht w]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    exact (hh s ((w.finite t).mem_toFinset.mp hs).2.1 w).symm
  intro t ht w
  simpa only [addition,hh t ht w] using ha t ht w

theorem registry (p W : Process) :
    regularWork d b p W ↔ dynamics d b (D d) p W := by
  constructor
  · rintro ⟨⟨h,k⟩,u⟩
    exact ⟨⟨h,fun t ht => ⟨(k t ht).1,fun w => ⟨((k t ht).2 w).1,(u t ht w).1.1⟩⟩⟩,
      fun t ht w => ((k t ht).2 w).2,fun t ht w => (u t ht w).2⟩
  rintro ⟨⟨h,k⟩,j,u⟩
  exact ⟨⟨h,fun t ht => ⟨(k t ht).1,fun w => ⟨((k t ht).2 w).1,j t ht w⟩⟩⟩,
     fun t ht w => ⟨⟨((k t ht).2 w).2,(u t ht w).1.trans (u t ht w).2.1⟩,(u t ht w)⟩⟩

theorem allPrices (P : Measure Stream) (p W : Process) (v : ℝ) :
    regularWork d b p W ∧ rate d P p W = v ↔
    dynamics d b (admitted d b) p W ∧ thresholdRate d b P p W = v := by
  rw [← dynamicsExchange,← registry]
  apply and_congr_right
  intro hr
  simp only [rate,thresholdRate,revenueBridge d b p W hr]

theorem systemOptimum (P : Measure Stream) :
    best d b P =
      sSup {v | ∃ p W, dynamics d b (admitted d b) p W ∧ thresholdRate d b P p W = v} := by
  simp only [best,allPrices d b P]
#print axioms sameDuration
#print axioms dynamicsExchange
#print axioms registry
#print axioms allPrices
#print axioms systemOptimum
end Search509
end



noncomputable section
namespace Search509.Source
open Search509 Set MeasureTheory
-- Use the reference's stated equations (7), (8), including equality in
-- Proposition 2, without assuming the manuscript's max-price formula.
structure Threshold (d : Station) where
  L : ℝ
  g : ℝ → ℝ
  pos : 0 < L
  cut : d.utility d.cap = d.waitCost L
  growth : StrictMonoOn d.waitCost (Ici 0)
  increasing : MonotoneOn d.utility (Icc 0 d.cap)
  free : d.duration 0 = d.cap
  positive : 0 < d.utility d.cap
  zero : d.utility 0 = 0
  full : g 0 = d.topPrice
  price : ∀ w ∈ Icc 0 L, g w ∈ Icc 0 d.topPrice
  atCut : ∀ w ∈ Icc 0 L, B d w (g w) = 0
  admits : ∀ w ∈ Icc 0 L, ∀ q ∈ Icc 0 d.topPrice, 0 ≤ B d w q ↔ q ≤ g w
variable {d : Station} (t : Threshold d)
theorem freeOnly : t.g t.L = 0 := by
  have hw : t.L ∈ Icc 0 t.L := ⟨t.pos.le,le_rfl⟩
  have h := t.price _ hw
  have e := t.atCut _ hw
  unfold B at e
  rw [← t.cut] at e
  have hp := (d.chosen _ h).1
  have hu := t.increasing hp (show d.cap ∈ Icc 0 d.cap from ⟨hp.1.trans hp.2,le_rfl⟩) hp.2
  rcases hp.1.eq_or_lt with hz|hz
  · rw [← hz,t.zero] at e; linarith [t.positive]
  exact le_antisymm (le_of_not_gt (fun hh => by linarith [mul_pos hh hz])) h.1
def boundary (t : Threshold d) : Boundary d where
  L := t.L
  Γ := t.g
  pos := t.pos
  cutoff := t.cut.symm
  larger := t.growth
  increasing := t.increasing
  free := t.free
  threshold := fun w hw => ⟨⟨t.price w hw,(t.atCut w hw).ge⟩,
    fun _ h => (t.admits w hw _ h.1).mp h.2⟩
  equality := t.atCut
  endpoints := ⟨t.full,freeOnly t⟩
theorem strictAgreement (P : Measure Stream) :
    {v | ∃ p W, regularWork d (boundary t) p W ∧ (p,W,rate d P p W) = v} =
    {v | ∃ p W, dynamics d (boundary t) (admitted d (boundary t)) p W ∧
        (p,W,thresholdRate d (boundary t) P p W) = v} := by
  ext v
  simp only [Set.mem_setOf_eq]
  apply exists_congr
  intro p
  apply exists_congr
  intro W
  rw [← dynamicsExchange,← registry]
  apply and_congr_right
  intro h
  simp only [thresholdRate,rate,revenueBridge _ _ _ _ h]
#print axioms freeOnly
#print axioms strictAgreement
end Search509.Source
end
