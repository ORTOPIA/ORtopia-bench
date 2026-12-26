
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Search467
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
def shares (u : Vec d) := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1
def queue (x u : Vec d) (i : Fin d) := max 0 (∑ j, x j) * u i
def drift (l m g x u : Vec d) (i : Fin d) :=
  l i - m i * (x i - queue x u i) - g i * queue x u i
def cost (c r : ℝ) (x u : Vec d) :=
  c * (∑ i, (queue x u i)^2) ^ (r/2)
def fair (d : ℕ) : Vec d := fun _ => 1/(d:ℝ)
def clean (x u : Vec d) := if (∑ i, x i) ≤ 0 then fair d else u

theorem fair_ok (hd : 0 < d) : shares (fair d) := by
  have hh : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _),?_⟩
  simp [fair,hh]

-- Replace any shares on idle states by the same deterministic action.
theorem idle (x u l m g : Vec d) (c r : ℝ) (hd : 0 < d) (hu : shares u) :
    shares (clean x u) ∧ drift l m g x (clean x u) = drift l m g x u ∧
      cost c r x (clean x u) = cost c r x u := by
  unfold clean
  split
  · rename_i h
    simp [fair_ok hd,cost,queue,max_eq_left h]
    funext i
    simp [drift,queue,max_eq_left h]
  · simp [hu]

-- For equal service and abandonment rates, the drift ignores all shares.
theorem neutral (l m x u v : Vec d) : drift l m m x u = drift l m m x v := by
  funext i
  unfold drift
  ring

theorem minimum (hd : 0 < d) (x u : Vec d) (hu : shares u) (c r : ℝ)
    (hc : 0 < c) (hr : 1 ≤ r) : cost c r x (fair d) ≤ cost c r x u := by
  let z := max 0 (∑ j, x j)
  let w := z * (1 / (d:ℝ))
  have hsum : ∑ i, queue x u i = z := by
    simp [queue, ← Finset.mul_sum, hu.2,z]
  have hf : ∑ i, queue x (fair d) i = z := by
    simp [queue, ← Finset.mul_sum, (fair_ok hd).2, z]
  have hq : ∀ i, (queue x (fair d) i)^2 =
      2*w*(queue x (fair d) i) - w^2 := by
    intro i
    change w^2 = 2*w*w-w^2
    ring
  have hb : ∑ i, (2*w*queue x u i-w^2) ≤ ∑ i, (queue x u i)^2 :=
    Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (queue x u i-w)])
  have h : ∑ i, (queue x (fair d) i)^2 ≤ ∑ i, (queue x u i)^2 := by
    simp only [hq, Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hb
    exact hb
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h (by linarith)) hc.le

-- Pathwise bound extends to every horizon without requiring joint measurability.
theorem horizon {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (hd : 0 < d) (x u : Ω → ℝ → Vec d) (hu : ∀ w t, shares (u w t))
    (c r : ℝ) (hc : 0 < c) (hr : 1 ≤ r) (T : ℝ) :
    (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (x w t) (fair d)) ∂volume ∂P) ≤
      (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (x w t) (u w t)) ∂volume ∂P) :=
  lintegral_mono fun w => lintegral_mono fun t =>
    ENNReal.ofReal_le_ofReal (minimum hd _ _ (hu w t) c r hc hr)

#print axioms fair_ok
#print axioms idle
#print axioms neutral
#print axioms minimum
#print axioms horizon
end Search467

-- Start of r23 mathematical audit
namespace R23Queues
open Search467 Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d k : ℕ}
abbrev Rates (d k : ℕ) := Fin d → Fin k → ℝ
def mean (π : Vec k) (r : Rates d k) (i : Fin d) := ∑ z, π z*r i z
def load (π : Vec k) (a m : Rates d k) (i : Fin d) := mean π a i / mean π m i
def offset (π : Vec k) (a m da dm : Rates d k) (i : Fin d) :=
  mean π da i - load π a m i * mean π dm i
def residual (π : Vec k) (a m : Rates d k) (i : Fin d) (z : Fin k) :=
  a i z - load π a m i * m i z
def env (π : Vec k) (a m : Rates d k) (D : Fin k → Fin k → ℝ) (i j : Fin d) :=
  2 * ∑ l, ∑ z, residual π a m i z * residual π a m j l * π z * D z l
def noise (π : Vec k) (a m : Rates d k) (D : Fin k → Fin k → ℝ)
    (α : ℝ) (i j : Fin d) :=
  let diag := if i = j then (Real.sqrt (2*mean π a i))^2 else 0
  if 1 < α then diag else if α = 1 then diag + env π a m D i j else env π a m D i j

theorem centered (π : Vec k) (a m : Rates d k) (i : Fin d) (h : 0 < mean π m i) :
    ∑ z, π z * residual π a m i z = 0 := by
  have eq (z : Fin k) : π z*residual π a m i z =
      π z*a i z - load π a m i * (π z*m i z) := by unfold residual; ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum]
  change mean π a i - (mean π a i/mean π m i)*mean π m i = 0
  rw [div_mul_cancel₀ _ h.ne',sub_self]

theorem singleRegime (π : Vec 1) (a m : Rates d 1) (D : Fin 1 → Fin 1 → ℝ)
    (i j : Fin d) (hm : 0 < mean π m i) (hp : π 0 = 1)
    (ha : 0 ≤ mean π a i) (α : ℝ) :
    noise π a m D α i j = if 1 ≤ α ∧ i = j then 2*mean π a i else 0 := by
  have h := centered π a m i hm
  rw [Fin.sum_univ_one,hp,one_mul] at h
  have hx : env π a m D i j = 0 := by simp [env,h]
  have he := Real.sq_sqrt (show 0 ≤ 2*mean π a i by linarith)
  rcases lt_trichotomy α 1 with h₁|h₁|h₁
  · simp [noise, not_lt.mpr h₁.le, h₁.ne, hx, not_le.mpr h₁]
  · simp only [noise,he,h₁,hx]
    simp
  · simp only [noise,he]
    simp [h₁,h₁.le]

variable {Ω : Type} [MeasurableSpace Ω]
abbrev Proc (Ω : Type) (d : ℕ) := Ω → ℝ → Vec d
def acts (u : Proc Ω d) := ∀ w t, 0 ≤ t → shares (u w t)
def stateEquation (x l m g : Vec d) (W U X : Proc Ω d) (w : Ω) :=
  X w 0 = x ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
    X w t i = x i + (∫ v in Set.Icc 0 t, drift l m g (X w v) (U w v) i) + W w t i
def performance (P : Measure Ω) (X U : Proc Ω d) (c r : ℝ) :=
  limsup (fun T : ℝ =>
    (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (X w t) (U w t)) ∂volume ∂P)
      / ENNReal.ofReal T) atTop

-- This is a pathwise statement and does not add joint measurability of the shares.
theorem equal_rates (P : Measure Ω) (hd : 0 < d) (x l m : Vec d) (W U X : Proc Ω d)
    (hu : acts U) (c r : ℝ) (hc : 0 < c) (hr : 1 ≤ r) :
    (∀ w, stateEquation x l m m W U X w ↔
      stateEquation x l m m W (fun _ _ => fair d) X w) ∧
    performance P X (fun _ _ => fair d) c r ≤ performance P X U c r := by
  constructor
  · intro w
    have e : ∀ t, drift l m m (X w t) (U w t) = drift l m m (X w t) (fair d) :=
      fun t => neutral _ _ _ _ _
    simp only [stateEquation,e]
  · unfold performance
    refine limsup_le_limsup ?_
    filter_upwards with T
    rw [div_eq_mul_inv,div_eq_mul_inv]
    apply mul_le_mul_right'
    apply lintegral_mono
    intro w
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc 0 T))] with t ht
    exact ENNReal.ofReal_le_ofReal (minimum hd _ _ (hu w t ht.1) c r hc hr)
#print axioms centered
#print axioms singleRegime
#print axioms equal_rates
end
end R23Queues

namespace QueuePolicy
open R23Queues Search467 MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
def past (P : Measure Ω) (U W : Proc Ω d) (s : ℝ) : MeasurableSpace Ω :=
  (⨆ t : Set.Icc (0:ℝ) s, MeasurableSpace.comap (fun w => (U w t,W w t)) inferInstance) ⊔
    MeasurableSpace.generateFrom {a : Set Ω | P a=0}
def causal (P : Measure Ω) (U W : Proc Ω d) :=
  ∀ s t : ℝ, 0≤s → s≤t → ∀ a : Set Ω, @MeasurableSet _ (past P U W s) a →
    ∀ b : Set (Vec d), MeasurableSet b →
      P (a ∩ {w | W w t-W w s ∈ b}) = P a * P {w | W w t-W w s ∈ b}
def regular (P : Measure Ω) (U W X : Proc Ω d) :=
  (∀ t, 0≤t → @Measurable _ _ (past P U W t) _ (fun w => X w t)) ∧
    ∀ᵐ w ∂P, ContinuousOn (X w) (Set.Ici 0)
abbrev Field (d : ℕ) := Vec d → Vec d → Vec d
def solves (P : Measure Ω) (x : Vec d) (f : Field d) (U W X : Proc Ω d) :=
  regular P U W X ∧ ∀ᵐ w ∂P, X w 0=x ∧ ∀ t : ℝ, 0≤t → ∀ i,
    X w t i=x i + (∫ s in Set.Icc 0 t, f (X w s) (U w s) i)+W w t i
def uniqueState (P : Measure Ω) (x : Vec d) (f : Field d) (U W X : Proc Ω d) :=
  solves P x f U W X ∧ ∀ Y, solves P x f U W Y → ∀ᵐ w ∂P, ∀ t, 0≤t → X w t = Y w t
def finiteWindows (P : Measure Ω) (f : Field d) (U X : Proc Ω d) (c r : ℝ) :=
  ∀ T : ℝ, 0<T →
    (∀ᵐ w ∂P, (∀ i, Integrable (fun s => f (X w s) (U w s) i) (volume.restrict (Set.Icc 0 T))) ∧
      Integrable (fun s => cost c r (X w s) (U w s)) (volume.restrict (Set.Icc 0 T))) ∧
    Measurable (fun w => ∫ s in Set.Icc 0 T, cost c r (X w s) (U w s))
def field (l m g : Vec d) : Field d :=
  fun z u i => l i-m i*z i+(m i-g i)*(max 0 (∑ j,z j)*u i)
def valid (P : Measure Ω) (x : Vec d) (f : Field d) (W U X : Proc Ω d) (c r : ℝ) :=
  acts U ∧ causal P U W ∧ uniqueState P x f U W X ∧ finiteWindows P f U X c r
theorem policyValues (P : Measure Ω) (x l m g : Vec d) (W U X : Proc Ω d) (c r : ℝ)
    (h : valid P x (field l m g) W U X c r) :
    valid P x (drift l m g) W U X c r ∧
    ∀ Y, solves P x (drift l m g) U W Y →
      performance P X U c r = performance P Y U c r := by
  have e : field l m g = drift l m g := by
    funext z u i
    unfold field drift queue
    ring
  rw [e] at h
  refine ⟨h,?_⟩
  intro Y hy
  have eq := h.2.2.1.2 Y hy
  unfold performance
  congr 1
  funext T
  congr 1
  apply lintegral_congr_ae
  filter_upwards [eq] with w hw
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc 0 T))] with s hs
  rw [hw s hs.1]
theorem noChoiceOfState (P : Measure Ω) (x l m g : Vec d) (W U : Proc Ω d) (c r : ℝ)
    (h : ∃ X, valid P x (field l m g) W U X c r) :
    ∃! v, ∃ Y, valid P x (drift l m g) W U Y c r ∧ performance P Y U c r=v := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨v,eq⟩ := policyValues P x l m g W U X c r hX
  refine ⟨_,⟨X,v,rfl⟩,?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  exact (eq Y hY.2.2.1.1).symm
#print axioms policyValues
#print axioms noChoiceOfState
end
end QueuePolicy

namespace QueuePolicy
open R23Queues Search467 MeasureTheory Filter
open scoped BigOperators ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {d k : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
def balanced (Q : Mat k) (π : Vec k) :=
  (∀ i, 0<π i) ∧ ∑ i, π i=1 ∧ ∀ j, (∑ i, π i*Q i j)=0
def critical (π : Vec k) (a m : Rates d k) := ∑ i, load π a m i=1
def beta (α : ℝ) := max (1/2) (1-α/2)
def stationary (π : Vec k) : Mat k := fun _ j => π j
def deviation (Q : Mat k) (π : Vec k) (D : Mat k) :=
  ∀ i j, (∑ z, (stationary π i z-Q i z)*(D z j+stationary π z j))=if i=j then 1 else 0
def service (a : Vec d) : Mat d := fun i j => if i=j then Real.sqrt (2*a i) else 0
def validNoise (C : Mat d) :=
  (∀ i j, C i j=C j i) ∧ ∀ v : Vec d, 0 ≤ ∑ i, ∑ j, v i*C i j*v j
def operational (P : Measure Ω) (x l m g : Vec d) (W U : Proc Ω d) (c r : ℝ) :=
  ∃ X, valid P x (field l m g) W U X c r
-- Infimum of costs determined by a policy alone; no attainment assumed.
def controlValues (P : Measure Ω) (x l m g : Vec d) (W : Proc Ω d) (c r : ℝ) :=
  {v | ∃ U, operational P x l m g W U c r ∧
    ∀ X, solves P x (field l m g) U W X → performance P X U c r=v}
def submittedValues (P : Measure Ω) (x l m g : Vec d) (W : Proc Ω d) (c r : ℝ) :=
  {v | ∃ U X, valid P x (drift l m g) W U X c r ∧ performance P X U c r=v}
theorem sameInfimum (P : Measure Ω) (x l m g : Vec d) (W : Proc Ω d) (c r : ℝ) :
    controlValues P x l m g W c r = submittedValues P x l m g W c r ∧
    sInf (controlValues P x l m g W c r) = sInf (submittedValues P x l m g W c r) := by
  suffices h : controlValues P x l m g W c r = submittedValues P x l m g W c r from
    ⟨h,congrArg sInf h⟩
  have e : field l m g = drift l m g := by
    funext z u i
    unfold field drift queue
    ring
  ext v
  constructor
  · rintro ⟨U,⟨X,h⟩,same⟩
    exact ⟨U,X,(policyValues P x l m g W U X c r h).1,same X h.2.2.1.1⟩
  · rintro ⟨U,X,h,rfl⟩
    rw [←e] at h
    refine ⟨U,⟨X,h⟩,?_⟩
    intro Y hy
    rw [e] at hy
    exact ((policyValues P x l m g W U X c r h).2 Y hy).symm
#print axioms sameInfimum
end
end QueuePolicy


namespace QueuePolicy
open Search467 R23Queues MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {d k : ℕ}
def gram (σ : Mat d) : Mat d := fun i j => ∑ l, σ l i * σ l j
theorem covariance (σ : Mat d) : validNoise (gram σ) := by
  constructor
  · intro i j
    unfold gram
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  intro v
  have eq : (∑ i, ∑ j, v i * gram σ i j * v j) =
      ∑ l, (∑ i, σ l i * v i)^2 := by
    simp only [gram,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    have swap (j : Fin d) : (∑ i, ∑ l, v i * (σ l i * σ l j) * v j) =
        ∑ l, ∑ i, v i * (σ l i * σ l j) * v j := Finset.sum_comm
    simp only [swap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem serviceProduct (v : Vec d) (i j : Fin d) :
    gram (service v) i j = if i=j then (Real.sqrt (2*v i))^2 else 0 := by
  by_cases e : i=j
  · subst j
    simp [gram,service,pow_two]
  · simp [gram,service,e,Ne.symm e]
-- The coefficient in reference lines 83-92 is σ'σ. No reversibility
-- assumption or symmetrisation of the printed environmental noise.
theorem allRegimes (π : Vec k) (a m : Rates d k) (D : Mat k) (α : ℝ) :
    (fun i j => if 1<α then gram (service (mean π a)) i j else if α=1 then
       gram (service (mean π a)) i j + env π a m D i j else env π a m D i j) =
    noise π a m D α := by
  funext i j
  rw [serviceProduct]
  rfl
theorem allPolicies (P : Measure Ω) (x : Vec d) (π : Vec k) (a m g da dm : Rates d k)
    (D : Mat k) (α : ℝ) (W : Proc Ω d) (c r : ℝ) :
    {v | (∃ σ : Mat d, gram σ = (fun i j => if 1<α then gram (service (mean π a)) i j else
            if α=1 then gram (service (mean π a)) i j + env π a m D i j else env π a m D i j)) ∧
       v ∈ controlValues P x (offset π a m da dm) (mean π m) (mean π g) W c r} =
    {v | (∃ σ : Mat d, gram σ = noise π a m D α) ∧ validNoise (noise π a m D α) ∧
       v ∈ submittedValues P x (offset π a m da dm) (mean π m) (mean π g) W c r} := by
  rw [allRegimes,(sameInfimum P x (offset π a m da dm) (mean π m) (mean π g) W c r).1]
  ext v
  constructor
  · rintro ⟨⟨σ,h⟩,a⟩
    exact ⟨⟨σ,h⟩,h ▸ covariance σ,a⟩
  · exact fun h => ⟨h.1,h.2.2⟩
#print axioms covariance
#print axioms serviceProduct
#print axioms allRegimes
#print axioms allPolicies
end
end QueuePolicy
