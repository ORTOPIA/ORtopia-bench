
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search524
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- primitives, clock. Joint cylinder test for disjoint intervals of each
-- unit-rate clock, also conditional on the exogenous demand path.
variable {Ω : Type} [MeasurableSpace Ω] {m r l : ℕ}
structure Network (Ω : Type) [MeasurableSpace Ω] (m r l : ℕ) where
  T : ℝ
  P : Measure Ω
  prob : IsProbabilityMeasure P
  a : Fin l → Fin m
  pool : Fin l → Fin r
  μ : Fin l → ℝ
  γ : Fin m → ℝ
  price : Fin r → ℝ
  penalty : Fin m → ℝ
  demand : Ω → Fin m → ℝ → ℝ
  N : Ω → Fin m → Fin 3 → ℝ → ℕ
def poisson (h : ℝ) (k : ℕ) := Real.exp (-h)*h^k/(Nat.factorial k : ℝ)
def clocks (d : Network Ω m r l) :=
  (∀ᵐ w ∂d.P, ∀ i j, d.N w i j 0 = 0) ∧
  ∀ (n : ℕ) (i : Fin n → Fin m) (j : Fin n → Fin 3) (s t : Fin n → ℝ)
    (k : Fin n → ℕ) (A : Set (Fin m → ℝ → ℝ)), MeasurableSet A →
    (∀ a, 0 ≤ s a ∧ s a < t a) →
    (∀ a b, a ≠ b → i a = i b → j a = j b → Disjoint (Ioc (s a) (t a)) (Ioc (s b) (t b))) →
      (d.P {w | d.demand w ∈ A ∧ ∀ a,
        d.N w (i a) (j a) (t a) - d.N w (i a) (j a) (s a) = k a}).toReal =
      (d.P {w | d.demand w ∈ A}).toReal * ∏ a, poisson (t a-s a) (k a)

abbrev Allocation (Ω : Type) (l : ℕ) := Ω → ℝ → Fin l → ℝ
abbrev Queue (Ω : Type) (m : ℕ) := Ω → ℝ → Fin m → ℝ
abbrev Staff (r : ℕ) := Fin r → ℝ
def arrivals (d : Network Ω m r l) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 0 (∫ u in Ioc 0 t, d.demand w i u)
def service (d : Network Ω m r l) (X : Allocation Ω l) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 1 (∫ u in Ioc 0 t, ∑ j, if d.a j = i then d.μ j * X w u j else 0)
def leave (d : Network Ω m r l) (Q : Queue Ω m) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 2 (∫ u in Ioc 0 t, d.γ i * Q w u i)
def obs (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) (t : ℝ) :=
  MeasurableSpace.generateFrom {A : Set Ω | ∃ u ∈ Icc 0 t, ∃ i : Fin m,
    ∃ B : Set (ℝ × ℝ × ℝ × ℝ), MeasurableSet B ∧
    A = {w | (d.demand w i u,arrivals d w u i, service d X w u i,leave d Q w u i) ∈ B}}

-- Separate all constraints on the policy from the sole staff-dependent row.
def runs (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) :=
  (∀ t ∈ Icc 0 d.T, Measurable[obs d X Q t] (fun w => X w t)) ∧
  (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, (∀ j, 0 ≤ X w t j) ∧
    ∀ i, 0 ≤ Q w t i ∧ Q w t i =
      arrivals d w t i - service d X w t i - leave d Q w t i -
      (∑ j, if d.a j = i then X w t j else 0))
def viable (d : Network Ω m r l) (b : Staff r) (X : Allocation Ω l) (Q : Queue Ω m) :=
  runs d X Q ∧ (∀ k, 0 ≤ b k) ∧
  (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ k, (∑ j, if d.pool j = k then X w t j else 0) ≤ b k)
def cost (d : Network Ω m r l) (b : Staff r) (Q : Queue Ω m) :=
  (∑ k, d.price k * b k) + ∑ i, d.penalty i * (∫ w, leave d Q w d.T i ∂d.P)
def extra (b : Staff r) (k : Fin r) (x : ℝ) : Staff r :=
  fun i => b i + if i = k then x else 0

-- Extra staffing may sit idle; no event clock or information changes.
theorem slack (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (b : Staff r) (k : Fin r) (x : ℝ) (hx : 0 ≤ x) (hv : viable d b X Q) :
    viable d (extra b k x) X Q ∧
    cost d (extra b k x) Q = cost d b Q + d.price k*x := by
  have hb (i : Fin r) : b i ≤ extra b k x i := by
    by_cases hi : i = k <;> simp [extra,hi,hx]
  constructor
  · refine ⟨hv.1,fun i => (hv.2.1 i).trans (hb i),?_⟩
    exact hv.2.2.mono fun w hw t ht i => (hw t ht i).trans (hb i)
  · simp [cost,extra,mul_add,Finset.sum_add_distrib,mul_ite]
    <;> ring

theorem cheaper (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (b : Staff r) (k : Fin r) (hk : d.price k < 0) (hv : viable d b X Q) :
    ∃ b', viable d b' X Q ∧ cost d b' Q < cost d b Q := by
  obtain ⟨a,c⟩ := slack d X Q b k 1 zero_le_one hv
  exact ⟨_,a,by rw [c,mul_one]; linarith⟩
#print axioms slack
#print axioms cheaper
end Search524
end

noncomputable section
namespace Search524
open MeasureTheory Set Filter
variable {Ω : Type} [MeasurableSpace Ω] {m r l : ℕ}
def valid (d : Network Ω m r l) :=
  0 < m ∧ 0 < r ∧ 0 ≤ d.T ∧ (∀ j, 0 < d.μ j) ∧ (∀ i, 0 < d.γ i) ∧
  clocks d ∧ (∀ᵐ w ∂d.P, ∀ i, ContinuousOn (d.demand w i) (Icc 0 d.T) ∧
    ∀ t ∈ Icc 0 d.T, 0 ≤ d.demand w i t) ∧
  (∀ i, Integrable (fun w => ∫ t in Ioc 0 d.T, d.demand w i t) d.P)

def regular (d : Network Ω m r l) (X : Allocation Ω l) : Prop :=
  ∀ᵐ w ∂d.P, ∀ j, IntegrableOn (fun t => X w t j) (Icc 0 d.T) ∧
    (∀ t ∈ Ico 0 d.T, ContinuousWithinAt (fun u => X w u j) (Ici t) t) ∧
    (∀ t ∈ Ioc 0 d.T, ∃ z, Tendsto (fun u => X w u j) (nhdsWithin t (Iio t)) (nhds z))

def inSystem (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) : Queue Ω m :=
  fun w t i => arrivals d w t i - service d X w t i - leave d Q w t i
def splitBalance (d : Network Ω m r l) (X : Allocation Ω l) (Q Z : Queue Ω m) :=
  ∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ i, 0 ≤ Z w t i ∧ Z w t i = inSystem d X Q w t i ∧
    0 ≤ Q w t i ∧ Q w t i = Z w t i - (∑ j, if d.a j = i then X w t j else 0)

-- Compare simultaneous Z,Q balances to the reduced variable Q for the entire
-- policy process.  Both forms use exactly the observed event history.
theorem removeZ (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) :
    runs d X Q ↔ (∀ t ∈ Icc 0 d.T, Measurable[obs d X Q t] (fun w => X w t)) ∧
      (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ j, 0 ≤ X w t j) ∧ ∃ Z, splitBalance d X Q Z := by
  constructor
  · rintro ⟨ho,hr⟩
    refine ⟨ho,hr.mono (fun w hw t ht => (hw t ht).1),inSystem d X Q,?_⟩
    refine hr.mono fun w hw t ht i => ?_
    obtain ⟨hx,hq⟩ := hw t ht
    have hh : 0 ≤ ∑ j, if d.a j = i then X w t j else 0 :=
      Finset.sum_nonneg fun j _ => by split <;> simp [hx]
    refine ⟨?_,rfl,hq i⟩
    unfold inSystem
    linarith [(hq i).1,(hq i).2]
  · rintro ⟨ho,hx,Z,hz⟩
    refine ⟨ho,(hx.and hz).mono fun w hw t ht => ⟨hw.1 t ht,fun i => ?_⟩⟩
    obtain ⟨_,he,hn,hq⟩ := hw.2 t ht i
    exact ⟨hn,by rw [hq,he]; rfl⟩

theorem initialZero (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (hd : valid d) (hr : runs d X Q) :
    ∀ᵐ w ∂d.P, (∀ i, inSystem d X Q w 0 i = 0 ∧ Q w 0 i = 0) ∧ ∀ j, X w 0 j = 0 := by
  obtain ⟨_,_,ht,_,_,hc,_⟩ := hd
  refine (hr.2.and hc.1).mono fun w hw => ?_
  obtain ⟨hx,hq⟩ := hw.1 0 ⟨le_rfl,ht⟩
  have hz (i : Fin m) : inSystem d X Q w 0 i = 0 := by
    simp [inSystem,arrivals,leave,service,hw.2]
  have hnn (i : Fin m) (j : Fin l) : 0 ≤ if d.a j = i then X w 0 j else 0 := by
    split <;> simp [hx]
  have hzero (i : Fin m) : Q w 0 i = 0 ∧ (∑ j, if d.a j = i then X w 0 j else 0) = 0 := by
    have hpos := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hnn i j)
    have hi := hz i
    unfold inSystem at hi
    constructor <;> linarith [(hq i).1,(hq i).2]
  refine ⟨fun i => ⟨hz i,(hzero i).1⟩,fun j => ?_⟩
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hnn (d.a j) z)).mp
    (hzero (d.a j)).2 j (Finset.mem_univ j)

theorem noActivity (d : Network Ω m r 0) (X : Allocation Ω 0) (Q : Queue Ω m)
    (hd : clocks d) (hr : runs d X Q) :
    ∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ i, service d X w t i = 0 ∧
      Q w t i = inSystem d X Q w t i := by
  refine (hd.1.and hr.2).mono fun w hw t ht i => ?_
  exact ⟨by simp [service,hw.1],by simpa [inSystem] using ((hw.2 t ht).2 i).2⟩

def plans (d : Network Ω m r l) (b : Staff r) :=
  {v : ℝ | ∃ X Q, regular d X ∧ viable d b X Q ∧ cost d b Q = v}

theorem everyStaff (d : Network Ω m r l) (b : Staff r) :
    plans d b = {v : ℝ | ∃ X Q Z, regular d X ∧ splitBalance d X Q Z ∧
      (∀ t ∈ Icc 0 d.T, Measurable[obs d X Q t] (fun w => X w t)) ∧
      (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ j, 0 ≤ X w t j) ∧
      (∀ k, 0 ≤ b k) ∧ (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ k,
        (∑ j, if d.pool j = k then X w t j else 0) ≤ b k) ∧ cost d b Q = v} := by
  ext v
  constructor
  · rintro ⟨X,Q,h,⟨hr,hb,hc⟩,hv⟩
    obtain ⟨ho,hx,Z,hz⟩ := (removeZ d X Q).mp hr
    exact ⟨X,Q,Z,h,hz,ho,hx,hb,hc,hv⟩
  · rintro ⟨X,Q,Z,h,hz,ho,hx,hb,hc,hv⟩
    exact ⟨X,Q,h,⟨(removeZ d X Q).mpr ⟨ho,hx,Z,hz⟩,hb,hc⟩,hv⟩
#print axioms removeZ
#print axioms initialZero
#print axioms noActivity
#print axioms everyStaff
end Search524
end
noncomputable section
namespace Search524
open MeasureTheory Set Filter
open scoped BigOperators
variable {Ω : Type} [MeasurableSpace Ω] {m r l : ℕ}
def initially (d : Network Ω m r l) (X : Allocation Ω l) (Q Z : Queue Ω m) :=
  ∀ᵐ w ∂d.P, (∀ j, X w 0 j = 0) ∧ ∀ i, arrivals d w 0 i = 0 ∧
    service d X w 0 i = 0 ∧ leave d Q w 0 i = 0 ∧ Q w 0 i = 0 ∧ Z w 0 i = 0
def stated (d : Network Ω m r l) (b : Staff r) (X : Allocation Ω l) (Q Z : Queue Ω m) :=
  regular d X ∧ splitBalance d X Q Z ∧ initially d X Q Z ∧
  (∀ t ∈ Icc 0 d.T, Measurable[obs d X Q t] (fun w => X w t)) ∧
  (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ j, 0 ≤ X w t j) ∧
  (∀ k, 0 ≤ b k) ∧ (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ k,
      (∑ j, if d.pool j = k then X w t j else 0) ≤ b k)

theorem policies (d : Network Ω m r l) (hd : valid d) (b : Staff r)
    (X : Allocation Ω l) (Q : Queue Ω m) :
    regular d X ∧ viable d b X Q ↔ ∃ Z, stated d b X Q Z := by
  constructor
  · rintro ⟨h,hr,hb,hc⟩
    obtain ⟨ho,hx,Z,hz⟩ := (removeZ d X Q).mp hr
    refine ⟨Z,h,hz,?_,ho,hx,hb,hc⟩
    have he := initialZero d X Q hd hr
    obtain ⟨_,_,ht,_,_,hclock,_⟩ := hd
    filter_upwards [he,hclock.1,hz] with w hw hw' hzw
    refine ⟨hw.2,?_⟩
    intro i
    have hh := (hzw 0 ⟨le_rfl,ht⟩ i).2.1
    exact ⟨by simp [arrivals,hw'],by simp [service,hw'],by simp [leave,hw'],
      (hw.1 i).2,hh.trans (hw.1 i).1⟩
  rintro ⟨Z,h,hz,_,ho,hx,hb,hc⟩
  exact ⟨h,(removeZ d X Q).mpr ⟨ho,hx,Z,hz⟩,hb,hc⟩

-- The operated law is evaluated on its abandonment-count marginal.
def realized (d : Network Ω m r l) (Q : Queue Ω m) (i : Fin m) :=
  fun w => leave d Q w d.T i
def objective (d : Network Ω m r l) (b : Staff r) (Q : Queue Ω m) :=
  (∑ k, d.price k * b k) + ∑ i, d.penalty i *
    (∫ x, x ∂Measure.map (realized d Q i) d.P)
theorem pushPay (d : Network Ω m r l) (b : Staff r) (Q : Queue Ω m)
    (hm : ∀ i, AEMeasurable (realized d Q i) d.P) :
    objective d b Q = cost d b Q := by
  unfold objective cost
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : ℝ => d.penalty i * z) (integral_map (hm i) measurable_id.aestronglyMeasurable)

def attainable (direct : Bool) (d : Network Ω m r l) (b : Staff r) :=
  {v : ℝ | ∃ X Q, (∀ i, AEMeasurable (realized d Q i) d.P) ∧
    if direct then regular d X ∧ viable d b X Q ∧ v = (cost d b Q : ℝ)
    else (∃ Z, stated d b X Q Z) ∧ v = (objective d b Q : ℝ)}
theorem allCosts (d : Network Ω m r l) (hd : valid d) (b : Staff r) :
    attainable true d b = attainable false d b := by
  ext v
  simp only [attainable,Set.mem_setOf_eq,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨X,Q,hm,h,ha,rfl⟩
    exact ⟨X,Q,hm,(policies d hd b X Q).mp ⟨h,ha⟩,by rw [pushPay d b Q hm]⟩
  rintro ⟨X,Q,hm,hs,rfl⟩
  obtain ⟨h,ha⟩ := (policies d hd b X Q).mpr hs
  exact ⟨X,Q,hm,h,ha,by rw [pushPay d b Q hm]⟩

def nested (direct : Bool) (d : Network Ω m r l) :=
  {x : ℝ | ∀ b : Staff r, (∀ i, 0 ≤ b i) → x ∈ lowerBounds (attainable direct d b)}
theorem staffing (d : Network Ω m r l) (hd : valid d) :
    nested true d = nested false d := by
  simp only [nested,allCosts d hd]
#print axioms policies
#print axioms pushPay
#print axioms allCosts
#print axioms staffing
end Search524
end


noncomputable section
namespace Search524
open MeasureTheory Set Filter
variable {Ω : Type} [MeasurableSpace Ω] {m r l : ℕ}
-- Pathwise domination uses the simultaneous balances; clocks need not
-- be independent after conditioning on the control.
theorem countBounds26 (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (h : runs d X Q) :
    ∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ i, 0 ≤ leave d Q w t i ∧
      Q w t i + leave d Q w t i ≤ arrivals d w t i ∧
      leave d Q w t i ≤ arrivals d w t i := by
  filter_upwards [h.2] with w hw
  intro t ht i
  obtain ⟨hx,hq⟩ := hw t ht
  have hn : 0 ≤ ∑ j, if d.a j = i then X w t j else 0 :=
    Finset.sum_nonneg fun j _ => by split <;> simp [hx]
  have hs : 0 ≤ service d X w t i := by unfold service; exact Nat.cast_nonneg _
  exact ⟨by unfold leave; exact Nat.cast_nonneg _, by linarith [(hq i).2],
    by linarith [(hq i).1,(hq i).2]⟩

theorem finite26 (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (i : Fin m) (ht : 0 ≤ d.T) (h : runs d X Q)
    (hm : AEMeasurable (realized d Q i) d.P)
    (hF : Integrable (fun w => arrivals d w d.T i) d.P) :
    Integrable (realized d Q i) d.P ∧
    (∫ w, realized d Q i w ∂d.P) ≤ ∫ w, arrivals d w d.T i ∂d.P := by
  have hb := (countBounds26 d X Q h).mono fun w hw => hw d.T ⟨ht,le_rfl⟩ i
  have hi : Integrable (realized d Q i) d.P := by
    apply hF.mono' hm.aestronglyMeasurable
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ realized d Q i w from hw.1)]
    exact hw.2.2
  exact ⟨hi,integral_mono_ae hi hF (hb.mono fun _ hw => hw.2.2)⟩

-- π is the projection that reads the count in a full operating record.
theorem operated26 {Y : Type} [MeasurableSpace Y] (d : Network Ω m r l)
    (Q : Queue Ω m) (i : Fin m) (record : Ω → Y)
    (π : Y → ℝ) (hm : AEMeasurable record d.P) (hp : Measurable π)
    (he : ∀ᵐ w ∂d.P, π (record w) = realized d Q i w) :
    (∫ y, π y ∂Measure.map record d.P) = ∫ w, leave d Q w d.T i ∂d.P := by
  rw [integral_map hm hp.aestronglyMeasurable]
  exact integral_congr_ae he
theorem twoLevels26 (d : Network Ω m r l) (hd : valid d) :
    {p : Staff r × ℝ | (∀ i, 0 ≤ p.1 i) ∧ IsGLB (attainable true d p.1) p.2} =
    {p : Staff r × ℝ | (∀ i, 0 ≤ p.1 i) ∧ IsGLB (attainable false d p.1) p.2} ∧
    ∀ x, IsGreatest (nested true d) x ↔ IsGreatest (nested false d) x := by
  constructor
  · simp only [allCosts d hd]
  · intro x; rw [staffing d hd]
#print axioms countBounds26
#print axioms finite26
#print axioms operated26
#print axioms twoLevels26
end Search524
end