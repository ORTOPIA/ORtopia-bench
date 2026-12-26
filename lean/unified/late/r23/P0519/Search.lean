import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search519
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- law: cylinder probabilities fix the entire IID law. No external conditional
-- expectation, average, or limsup operator.
abbrev Path := ℕ → ℝ
structure Input where
  τ : ℕ
  positive : 0 < τ
  F : Measure ℝ
  P : Measure Path
  one : IsProbabilityMeasure F
  prob : IsProbabilityMeasure P
  nn : ∀ᵐ z ∂F, 0 ≤ z
  finiteMean : Integrable id F
  iid : ∀ (s : Finset ℕ) (B : ℕ → Set ℝ), (∀ k, MeasurableSet (B k)) →
    P {w | ∀ k ∈ s, w k ∈ B k} = ∏ k in s, F (B k)
  h : ℝ
  p : ℝ
  positiveFees : 0 < h ∧ 0 < p

-- receipt, review, initial. Slot zero is current inventory. Later slots
-- denote committed receipts; only the first τ entries are visible.
abbrev Orders := Path → ℕ → ℝ
abbrev Rule := ℕ → Path → ℝ
def stock (q : Orders) (w : Path) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (stock q w k - w k) 0 + q w (k+1)
def ending (q : Orders) (w : Path) (t : ℕ) := max (stock q w t - w t) 0
def lost (q : Orders) (w : Path) (t : ℕ) := max (w t - stock q w t) 0
def review (d : Input) (q : Orders) (w : Path) (t k : ℕ) :=
  if k = 0 then stock q w t else if k < d.τ then q w (t+k) else 0
def executes (d : Input) (q : Orders) (A : Rule) :=
  (∀ t, Measurable (A t)) ∧ ∀ w : Path, (∀ k, 0 ≤ w k) →
    (∀ t < d.τ, q w t = 0) ∧ ∀ t, q w (t+d.τ) = A t (review d q w t) ∧
      0 ≤ q w (t+d.τ)

def projectionPath (z x : Path) : ℕ → ℝ
  | 0 => max (z 0 - x 0) 0
  | k+1 => max (projectionPath z x k + z (k+1) - x (k+1)) 0
def projectionMean (d : Input) (z : Path) :=
  ∫ x, projectionPath z x (d.τ-1) ∂d.P
def target (d : Input) (u : ℝ) : Rule := fun _ z => max (u-projectionMean d z) 0
def conditional (d : Input) (q : Orders) :=
  ∀ t : ℕ, ∀ A : Set Path, MeasurableSet A →
    (∫ w in (fun w => review d q w t) ⁻¹' A,
      ending q w (t+(d.τ-1)) ∂d.P) =
    ∫ w in (fun w => review d q w t) ⁻¹' A,
      projectionMean d (review d q w t) ∂d.P

theorem forecast (d : Input) (q : Orders) (t : ℕ) (w : Path) (k : ℕ) (hk : k < d.τ) :
    projectionPath (review d q w t) (fun i => w (t+i)) k = ending q w (t+k) := by
  induction k with
  | zero => simp [projectionPath,review,ending]
  | succ k ih =>
    rw [projectionPath,ih (by omega)]
    simp only [review,Nat.succ_ne_zero,if_false,hk,if_true,Nat.add_succ]
    unfold ending
    rw [stock]

theorem arrivalForecast (d : Input) (q : Orders) (t : ℕ) (w : Path) :
    projectionPath (review d q w t) (fun i => w (t+i)) (d.τ-1) + q w (t+d.τ) =
      stock q w (t+d.τ) := by
  have h := d.positive
  rw [forecast _ _ _ _ _ (by omega)]
  have e : t+d.τ = (t+(d.τ-1))+1 := by omega
  conv_rhs => rw [e,stock]
  unfold ending
  rw [← e]

-- Cost rate with an extended nonnegative integral also covers +∞.
def fee (d : Input) (q : Orders) (w : Path) (t : ℕ) :=
  d.h * ending q w t + d.p * lost q w t
def splitFee (d : Input) (q : Orders) (w : Path) (t : ℕ) :=
  d.h * (stock q w t - w t) + (d.h+d.p) * lost q w t

def rate (d : Input) (f : Path → ℕ → ℝ) :=
  limsup (fun n : ℕ => ∫⁻ w, ENNReal.ofReal
    ((∑ i in Finset.range (n+1), f w (d.τ+i)) / ((n:ℝ)+1)) ∂d.P) atTop

theorem sameRate (d : Input) (q : Orders) :
    rate d (fee d q) = rate d (splitFee d q) := by
  have h : fee d q = splitFee d q := by
    funext w t
    unfold fee splitFee ending lost
    rcases le_total (stock q w t) (w t) with he|he
    · rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)]
      ring
  rw [h]
#print axioms forecast
#print axioms arrivalForecast
#print axioms sameRate
end Search519
end

noncomputable section
namespace Search519
open MeasureTheory Set Filter
open scoped ENNReal BigOperators

theorem support (d : Input) : ∀ᵐ w ∂d.P, ∀ t, 0 ≤ w t := by
  rw [ae_all_iff]
  intro t
  have hf : d.F (Ici 0)ᶜ = 0 := d.nn
  have hi := d.iid {t} (fun _ => (Ici (0:ℝ))ᶜ) (fun _ => measurableSet_Ici.compl)
  simp only [Finset.prod_singleton,hf] at hi
  change d.P {w | ¬ 0 ≤ w t} = 0
  simpa using hi

theorem stockCongr (q r : Orders) (w v : Path) (t : ℕ)
    (h : ∀ k ≤ t, q w k = r v k) (h' : ∀ k < t, w k = v k) :
    stock q w t = stock r v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stock,stock,ih (fun k hk => h k (by omega)) (fun k hk => h' k (by omega)),
      h' t (by omega), h _ le_rfl]

-- The order received at s is forced entirely by demands before s-τ.
theorem determined (d : Input) (q r : Orders) (A : Rule)
    (hq : executes d q A) (hr : executes d r A) (w v : Path)
    (hw : ∀ k, 0 ≤ w k) (hv : ∀ k, 0 ≤ v k) (s : ℕ) :
    (∀ k < s-d.τ, w k = v k) → q w s = r v s := by
  have ht := d.positive
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hp
    by_cases hs : s < d.τ
    · rw [(hq.2 w hw).1 s hs,(hr.2 v hv).1 s hs]
    let t := s-d.τ
    have he : t+d.τ = s := by dsimp [t]; omega
    have lower : ∀ k < s, q w k = r v k :=
      fun k hk => ih k hk fun j hj => hp j (by omega)
    have hh : review d q w t = review d r v t := by
      funext k
      unfold review
      split
      · exact stockCongr q r w v t (fun j hj => lower j (by omega)) hp
      split
      · exact lower _ (by omega)
      · rfl
    have h1 := (hq.2 w hw).2 t
    have h2 := (hr.2 v hv).2 t
    rw [he,hh] at h1
    rw [he] at h2
    exact h1.1.trans h2.1.symm

theorem uniqueRate (d : Input) (q r : Orders) (A : Rule)
    (hq : executes d q A) (hr : executes d r A) :
    rate d (fee d q) = rate d (fee d r) := by
  unfold rate
  apply congrArg (fun f : ℕ → ℝ≥0∞ => limsup f atTop)
  funext n
  apply lintegral_congr_ae
  filter_upwards [support d] with w hw
  have ha (s : ℕ) := determined d q r A hq hr w w hw hw s (fun _ _ => rfl)
  have hs (s : ℕ) : stock q w s = stock r w s :=
    stockCongr _ _ _ _ _ (fun j _ => ha j) (fun _ _ => rfl)
  simp only [fee,ending,lost,hs]

def selection (d : Input) (pil : Bool) (A : Rule) :=
  pil = true → ∃ u : ℝ, 0 ≤ u ∧ A = target d u
def costs (d : Input) (pil : Bool) :=
  {c | ∃ A q, selection d pil A ∧ executes d q A ∧ rate d (fee d q) = c}
def values (d : Input) (pil : Bool) := sInf (costs d pil)
theorem comparison (d : Input) : values d false ≤ values d true := by
  apply sInf_le_sInf
  rintro c ⟨A,q,_,ha,hc⟩
  exact ⟨A,q,by simp [selection],ha,hc⟩
#print axioms support
#print axioms stockCongr
#print axioms determined
#print axioms uniqueRate
#print axioms comparison
end Search519
end

