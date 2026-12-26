import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search515
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- initial, policyDomain, quote, demand, balance, receipt.
-- No code that conflates period and inventory; prices chosen before the draw.
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Rule (n : ℕ) := ℕ → Vec n → Vec n
structure Shop (n : ℕ) where
  initial : Vec n
  nonneg : ∀ i, 0 ≤ initial i
  prices : Set (Vec n)
  f : Vec n → Vec n
  Q : Vec n → Measure (Vec n)
  prob : ∀ p ∈ prices, IsProbabilityMeasure (Q p)
  B : ℝ
  noiseData : ∀ p ∈ prices, (∀ i, Integrable (fun z => z i) (Q p) ∧
    (∫ z, z i ∂Q p) = 0) ∧ (∀ᵐ z ∂Q p, (∑ i, (z i)^2) ≤ B^2)

def demand (d : Shop n) (p z : Vec n) : Vec n := fun i => d.f p i + z i
def sales (y x : Vec n) : Vec n := fun i => min (x i) (y i)
def post (alt : Bool) (y x : Vec n) : Vec n :=
  if alt then fun i => y i - sales y x i else fun i => max (y i - x i) 0
def receipt (p y x : Vec n) := ∑ i, p i * sales y x i

-- history, draw, martingale: conditional moment identities tested against
-- all Borel history events and every event in the larger pre-quote filtration.
variable {Ω : Type} [MeasurableSpace Ω]
def sampling (d : Shop n) (P : Measure Ω) (F : MeasurableSpace Ω)
    (p : Ω → Vec n) (ξ : Ω → Vec n) (t : ℕ) (H : Ω → Fin t → Vec n) :=
  IsProbabilityMeasure P ∧ Measurable[F] p ∧
  (∀ i, Integrable (fun w => ξ w i) P ∧
    ∀ A, MeasurableSet[F] A → (∫ w in A, ξ w i ∂P) = 0) ∧
  (∀ A : Set Ω, MeasurableSet[MeasurableSpace.comap (fun w => (p w,H w)) inferInstance] A →
    ∀ B : Set (Vec n), MeasurableSet B →
    P (A ∩ ξ ⁻¹' B) = ∫⁻ w in A, d.Q (p w) B ∂P)

-- induced, season: iterate the actual conditional kernel, including prices
-- that respond discontinuously to the previous inventory.
def season (d : Shop n) (π : Rule n) (alt : Bool) : ℕ → ℕ → Vec n → ℝ
  | 0, _, _ => 0
  | k+1, t, y =>
    let p := π t y
    ∫ z, (receipt p y (demand d p z) +
      season d π alt k (t+1) (post alt y (demand d p z))) ∂d.Q p

theorem balance (y x : Vec n) : post true y x = post false y x := by
  funext i
  rcases le_total (x i) (y i) with h|h
  · simp [post,sales,min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  · simp [post,sales,min_eq_right h,max_eq_right (sub_nonpos.mpr h)]

theorem allSeasons (d : Shop n) (π : Rule n) (T : ℕ) :
    ∀ t y, season d π true T t y = season d π false T t y := by
  induction T with
  | zero => intro t y; rfl
  | succ k ih =>
    intro t y
    simp only [season, balance, ih]

-- A conditionally centered draw remains centered after multiplying by a
-- fixed current quote; the receipt itself is inventory-capped.
theorem uncappedMean (d : Shop n) (p : Vec n) (hp : p ∈ d.prices) (i : Fin n) :
    (∫ z, p i * demand d p z i ∂d.Q p) = p i * d.f p i := by
  letI := d.prob p hp
  obtain ⟨hz,hm⟩ := (d.noiseData p hp).1 i
  unfold demand
  rw [integral_mul_left,integral_add (integrable_const _) hz,hm]
  simp

theorem stockout : ((1:ℝ)*min (2:ℝ) 1+1*min 0 1)/2 < 1*((2+0)/2) := by
  norm_num
#print axioms balance
#print axioms allSeasons
#print axioms uncappedMean
#print axioms stockout
end Search515
end

noncomputable section
namespace Search515
open MeasureTheory Set
open scoped BigOperators
variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
abbrev Shock (Ω : Type) (n : ℕ) := ℕ → Ω → Vec n
variable (d : Shop n) (π : Rule n) (ξ : Shock Ω n)

-- t is number of completed periods. Quotes in the manuscript start at one.
def state (w : Ω) : ℕ → Vec n
  | 0 => d.initial
  | t+1 =>
    let y := state w t
    post false y (demand d (π (t+1) y) (ξ (t+1) w))
def price (t : ℕ) (w : Ω) := π (t+1) (state d π ξ w t)
def actual (t : ℕ) (w : Ω) :=
  receipt (price d π ξ t w) (state d π ξ w t)
    (demand d (price d π ξ t w) (ξ (t+1) w))
def history (t : ℕ) (w : Ω) : Fin t → Vec n := fun j => ξ (j.val+1) w
def information (F : ℕ → MeasurableSpace Ω) (T : ℕ) :=
  Monotone F ∧ (∀ t ≤ T, Measurable[F t] (fun w => (history ξ t w,state d π ξ w t))) ∧
  (∀ t < T, Measurable[F t] (price d π ξ t) ∧ ∀ w, price d π ξ t w ∈ d.prices)

-- Integral test formulation of the joint (opening stock, innovation) law.
-- It quantifies over every measurable integrable test, no revenue equality as input.
def joint (P : Measure Ω) (t : ℕ) :=
  ∀ f : Vec n × Vec n → ℝ, Measurable f →
    Integrable (fun w => f (state d π ξ w t,ξ (t+1) w)) P →
    (∫ w, f (state d π ξ w t,ξ (t+1) w) ∂P) =
      ∫ w, (∫ z, f (state d π ξ w t,z) ∂d.Q (price d π ξ t w)) ∂P

def test (t k : ℕ) (u : Vec n × Vec n) :=
  let p := π (t+1) u.1
  let x := demand d p u.2
  receipt p u.1 x + season d π false k (t+2) (post false u.1 x)
def tail (t k : ℕ) (w : Ω) := season d π false k (t+1) (state d π ξ w t)
def booked (w : Ω) : ℕ → ℝ
  | 0 => 0
  | t+1 => booked w t + actual d π ξ t w

theorem receiptSum (w : Ω) (T : ℕ) :
    booked d π ξ w T = ∑ t in Finset.range T, actual d π ξ t w := by
  induction T with
  | zero => simp [booked]
  | succ t ih => rw [booked,ih,Finset.sum_range_succ]

variable (P : Measure Ω) [IsProbabilityMeasure P]

def finiteChecks (T : ℕ) :=
  (∀ t < T, joint d π ξ P t ∧ Integrable (actual d π ξ t) P) ∧
  (∀ t k, t+k < T → Measurable (test d π t k)) ∧
  ∀ t k, t+k ≤ T → Integrable (tail d π ξ t k) P

theorem roll (t k : ℕ)
    (hj : joint d π ξ P t) (hm : Measurable (test d π t k))
    (ha : Integrable (actual d π ξ t) P) (hv : Integrable (tail d π ξ (t+1) k) P) :
    (∫ w, tail d π ξ t (k+1) w ∂P) = (∫ w, actual d π ξ t w ∂P) +
      ∫ w, tail d π ξ (t+1) k w ∂P := by
  rw [← integral_add ha hv]
  have he : (fun w => test d π t k (state d π ξ w t,ξ (t+1) w)) =
      fun w => actual d π ξ t w + tail d π ξ (t+1) k w := by
    funext w
    unfold actual tail price
    rw [state]
    rfl
  rw [← he,hj _ hm (he.symm ▸ ha.add hv)]
  simp only [tail,season,test,price]

theorem cashflow (T : ℕ) (h : finiteChecks d π ξ P T) :
    (∫ w, (∑ t in Finset.range T, actual d π ξ t w) ∂P) =
      season d π true T 1 d.initial := by
  have hp : ∀ t k, t+k = T →
      Integrable (fun w => booked d π ξ w t) P ∧
      (∫ w, booked d π ξ w t ∂P) + (∫ w, tail d π ξ t k w ∂P) =
        season d π false T 1 d.initial := by
    intro t
    induction t with
    | zero =>
      intro k hk
      have hk' : k = T := by omega
      subst k
      simp [booked,tail,state]
    | succ t ih =>
      intro k hk
      obtain ⟨hi,he⟩ := ih (k+1) (by omega)
      obtain ⟨hj,ha⟩ := h.1 t (by omega)
      rw [roll d π ξ P t k hj (h.2.1 _ _ (by omega)) ha (h.2.2 _ _ (by omega))] at he
      simp only [booked]
      exact ⟨hi.add ha,by rw [integral_add hi ha,add_assoc]; exact he⟩
  have he := (hp T 0 (by omega)).2
  simpa [receiptSum,tail,season,allSeasons] using he
#print axioms receiptSum
#print axioms roll
#print axioms cashflow
end Search515
end

