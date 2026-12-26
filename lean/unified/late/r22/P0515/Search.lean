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
