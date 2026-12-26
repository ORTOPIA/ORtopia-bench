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


noncomputable section
namespace Search515.EveryPolicy
open Search515 MeasureTheory Set
open scoped BigOperators
variable {n : ℕ} {Price Ω : Type} [instP : MeasurableSpace Price] [instW : MeasurableSpace Ω]
-- Price may itself be the given relative Borel space of feasible quotations,
-- including the endpoint. The same multiplication convention applies on both sides.
structure Input (n : ℕ) (Price : Type) where
  Y : Vec n
  T : ℕ
  f : Price → Vec n
  noise : Price → Measure (Vec n)
  bill : Price → Fin n → ℝ → ℝ
abbrev Policy (n : ℕ) (Price : Type) := ℕ → Vec n → Price
variable (d : Input n Price) (a : Policy n Price) (ξ : Shock Ω n)

def stock (s : Bool) (w : Ω) : ℕ → Vec n
  | 0 => d.Y
  | t+1 =>
    let y := stock s w t
    let p := a (t+1) y
    post s y (fun i => d.f p i + ξ (t+1) w i)
def posted (s : Bool) (t : ℕ) (w : Ω) := a (t+1) (stock d a ξ s w t)
def period (s : Bool) (t : ℕ) (w : Ω) :=
  let p := posted d a ξ s t w
  let y := stock d a ξ s w t
  ∑ i, d.bill p i (min (d.f p i + ξ (t+1) w i) (y i))
def total (s : Bool) (w : Ω) := ∑ t in Finset.range d.T, period d a ξ s t w
theorem inventory : stock d a ξ true = stock d a ξ false := by
  funext w t
  induction t with
  | zero => rfl
  | succ t ih => simp only [stock,ih,balance]
theorem billing : posted d a ξ true = posted d a ξ false ∧
    period d a ξ true = period d a ξ false ∧ total d a ξ true = total d a ξ false := by
  have hp : posted d a ξ true = posted d a ξ false := by
    funext t w
    simp only [posted,inventory]
  have hh : period d a ξ true = period d a ξ false := by
    funext t w
    simp only [period,hp,inventory]
  exact ⟨hp,hh,by funext w; simp only [total,hh]⟩
variable (P : @Measure Ω instW) (F : ℕ → MeasurableSpace Ω)
def lawful (s : Bool) :=
  IsProbabilityMeasure P ∧ Monotone F ∧ F d.T ≤ instW ∧
  (∀ t ≤ d.T, Measurable[F t] (fun w => (history ξ t w,stock d a ξ s w t))) ∧
  (∀ t < d.T, Measurable[F t] (posted d a ξ s t) ∧
   (∀ i, Integrable (fun w => ξ (t+1) w i) P ∧ ∀ A, MeasurableSet[F t] A →
     (∫ w in A, ξ (t+1) w i ∂P) = 0) ∧
   ∀ A : Set Ω, MeasurableSet[MeasurableSpace.comap
       (fun w => (posted d a ξ s t w,history ξ t w)) inferInstance] A →
     ∀ B : Set (Vec n), MeasurableSet B →
       P (A ∩ (ξ (t+1)) ⁻¹' B) = ∫⁻ w in A, d.noise (posted d a ξ s t w) B ∂P) ∧
  Integrable (total d a ξ s) P
#check @lawful
theorem sameInformation : lawful (instP:=instP) (instW:=instW) d a ξ P F true ↔ lawful (instP:=instP) (instW:=instW) d a ξ P F false := by
  simp only [lawful,(billing d a ξ).1,(billing d a ξ).2.2,inventory]
-- The domain rule and endpoint convention are identical even in cases
-- where only the full-season cash flow (not each summand) is integrable.
def outcomes (s : Bool) :=
  {z : Policy n Price × ℝ | ∃ ξ' : Shock Ω n, lawful (instP:=instP) (instW:=instW) d z.1 ξ' P F s ∧
     z.2 = ∫ w, total d z.1 ξ' s w ∂P}
#check @outcomes
theorem everySeason : outcomes (instP:=instP) (instW:=instW) d P F true = outcomes (instP:=instP) (instW:=instW) d P F false := by
  ext z
  simp only [outcomes,Set.mem_setOf_eq,sameInformation]
  apply exists_congr
  intro ξ'
  rw [(billing d z.1 ξ').2.2]
#print axioms inventory
#print axioms billing
#print axioms sameInformation
#print axioms everySeason
end Search515.EveryPolicy
end


noncomputable section
namespace Search515.EveryPolicy
open Search515 MeasureTheory Set
open scoped BigOperators ENNReal
variable {n : ℕ} {Price Ω : Type} [instP : MeasurableSpace Price] [instW : MeasurableSpace Ω]
variable (d : Input n Price) (a : Policy n Price) (ξ : Shock Ω n)
def policyDomain (prices : Set Price) :=
  ∀ t < d.T, ∀ b : Vec n, (∀ i, 0 ≤ b i) → a (t+1) b ∈ prices
def normSq (z : Vec n) := ∑ i, (z i)^2
def boundedNoise (prices : Set Price) (B : ℝ) :=
  0 ≤ B ∧ ∀ p ∈ prices, d.noise p {z | ¬normSq z ≤ B^2} = 0
theorem stockRange (hY : ∀ i, 0 ≤ d.Y i) (s : Bool) (t : ℕ) (w : Ω) (i : Fin n) :
    0 ≤ stock d a ξ s w t i := by
  cases s
  · cases t with
    | zero => exact hY i
    | succ k =>
      rw [stock]
      exact le_max_right _ _
  · rw [inventory]
    cases t with
    | zero => exact hY i
    | succ k =>
      rw [stock]
      exact le_max_right _ _
theorem validPosts (prices : Set Price) (hp : policyDomain d a prices)
    (hY : ∀ i, 0 ≤ d.Y i) (s : Bool) (t : ℕ) (ht : t < d.T) (w : Ω) :
    posted d a ξ s t w ∈ prices :=
  hp t ht _ (stockRange d a ξ hY s t w)

variable (P : @Measure Ω instW) (F : ℕ → MeasurableSpace Ω)
def martingale (s : Bool) (B : ℝ) :=
  ∀ t < d.T, (∀ i, Integrable (fun w => ξ (t+1) w i) P ∧
    (∀ A, MeasurableSet[F t] A → (∫ w in A, ξ (t+1) w i ∂P) = 0) ∧
    (∀ U : Set Price, MeasurableSet U →
      (∫ w in (posted d a ξ s t) ⁻¹' U, ξ (t+1) w i ∂P) = 0)) ∧
    ∀ᵐ w ∂P, normSq (ξ (t+1) w) ≤ B^2

theorem centered (prices : Set Price) (B : ℝ) (hp : policyDomain d a prices)
    (hY : ∀ i, 0 ≤ d.Y i) (hn : boundedNoise d prices B) (s : Bool)
    (h : lawful (instP:=instP) (instW:=instW) d a ξ P F s) :
    martingale (instP:=instP) (instW:=instW) d a ξ P F s B := by
  intro t ht
  obtain ⟨hmeas,hzero,hlaw⟩ := h.2.2.2.2.1 t ht
  constructor
  · intro i
    exact ⟨(hzero i).1,(hzero i).2,fun U hU => (hzero i).2 _ (hmeas hU)⟩
  have hc : Continuous (normSq (n:=n)) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  have hb : MeasurableSet {z : Vec n | ¬normSq z ≤ B^2} := by
    simp only [not_le]
    exact (isOpen_lt continuous_const hc).measurableSet
  have hz := hlaw Set.univ MeasurableSet.univ _ hb
  have zero (w : Ω) : d.noise (posted d a ξ s t w) {z | ¬normSq z ≤ B^2} = 0 :=
    hn.2 _ (validPosts d a ξ prices hp hY s t ht w)
  simp only [Set.univ_inter,zero,lintegral_zero] at hz
  exact hz

def audited (prices : Set Price) (B : ℝ) (s : Bool) :=
  policyDomain d a prices ∧ lawful (instP:=instP) (instW:=instW) d a ξ P F s ∧
  martingale (instP:=instP) (instW:=instW) d a ξ P F s B
theorem fullPolicies (prices : Set Price) (B : ℝ) (hY : ∀ i, 0 ≤ d.Y i)
    (hn : boundedNoise d prices B) :
    (policyDomain d a prices ∧ lawful (instP:=instP) (instW:=instW) d a ξ P F false) ↔
    audited (instP:=instP) (instW:=instW) d a ξ P F prices B true := by
  have he := sameInformation (instP:=instP) (instW:=instW) d a ξ P F
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,he.mpr h,centered (instP:=instP) (instW:=instW)
      d a ξ P F prices B hp hY hn true (he.mpr h)⟩
  exact fun h => ⟨h.1,he.mp h.2.1⟩
#print axioms stockRange
#print axioms validPosts
#print axioms centered
#print axioms fullPolicies
end Search515.EveryPolicy
end



noncomputable section
namespace Search515.EveryPolicy
open Search515 MeasureTheory Set
variable {n : ℕ} {Price Ω : Type} [instP : MeasurableSpace Price] [instW : MeasurableSpace Ω]
variable (d : Input n Price) (P : @Measure Ω instW) (F : ℕ → MeasurableSpace Ω)
-- Project a common feasible joint noise process, retaining actions, the
-- entire inventory history, all receipts, and the true season expectation.
theorem pricedGraph (prices : Set Price) (B : ℝ) (hY : ∀ i, 0 ≤ d.Y i)
    (hn : boundedNoise d prices B) :
    {v | ∃ a ξ, (policyDomain d a prices ∧
      lawful (instP:=instP) (instW:=instW) d a ξ P F false) ∧
      (a,ξ,posted d a ξ false,stock d a ξ false,period d a ξ false,
         ∫ w, total d a ξ false w ∂P) = v} =
    {v | ∃ a ξ, audited (instP:=instP) (instW:=instW) d a ξ P F prices B true ∧
      (a,ξ,posted d a ξ true,stock d a ξ true,period d a ξ true,
         ∫ w, total d a ξ true w ∂P) = v} := by
  ext v
  simp only [mem_setOf_eq]
  apply exists_congr
  intro a
  apply exists_congr
  intro ξ
  obtain ⟨hp,hr,h⟩ := billing d a ξ
  rw [fullPolicies (instP:=instP) (instW:=instW) d a ξ P F prices B hY hn, hp, inventory, hr,h]
theorem normalize (ht : 0 < d.T) :
    ∀ i, (d.T:ℝ) * (d.Y i / d.T) = d.Y i := by
  have hn : (d.T:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  intro i
  rw [mul_comm,div_mul_cancel₀ _ hn]
theorem countdown (t : ℕ) (h1 : 1 ≤ t) (ht : t ≤ d.T) :
    {h : ℕ | ∃ j, 1 ≤ j ∧ j < t ∧ h = d.T-j+1} =
      Set.Icc (d.T-t+2) d.T := by
  ext h
  constructor
  · rintro ⟨j,hj,hk,rfl⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hu⟩
    exact ⟨d.T-h+1,by omega,by omega,by omega⟩
-- For every pair of admissible prices, either indexing of the Wasserstein
-- regularity test checks exactly the same pairs of measures and rates.
theorem noiseIndex (prices : Set Price) (g : Vec n → Price)
    (h : ∀ p ∈ prices, g (d.f p) = p) (L : ℝ)
    (W : Measure (Vec n) → Measure (Vec n) → ℝ) :
    (∀ p ∈ prices, ∀ q ∈ prices, W (d.noise p) (d.noise q) ≤ L * Real.sqrt (normSq (d.f p - d.f q))) ↔
    (∀ u ∈ d.f '' prices, ∀ v ∈ d.f '' prices,
      W (d.noise (g u)) (d.noise (g v)) ≤ L * Real.sqrt (normSq (u - v))) := by
  constructor
  · rintro a _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [h p hp,h q hq]
    exact a p hp q hq
  intro a p hp q hq
  have e := a _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rwa [h p hp,h q hq] at e
#print axioms pricedGraph
#print axioms normalize
#print axioms countdown
#print axioms noiseIndex
end Search515.EveryPolicy
end
