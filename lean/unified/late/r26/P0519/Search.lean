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


noncomputable section
namespace Search519
open MeasureTheory Set
open scoped ENNReal
-- Reference projection: use fresh iid future demands and credit the actual
-- outstanding receipts. z 0 is inventory already on hand, not an extra delivery.
def before (z x : Path) : ℕ → ℝ
  | 0 => z 0
  | k+1 => max (before z x k - x k) 0 + z (k+1)
def projected (d : Input) (z : Path) :=
  ∫ x, max (before z x (d.τ-1) - x (d.τ-1)) 0 ∂d.P
theorem sameProjection (z x : Path) (k : ℕ) :
    max (before z x k - x k) 0 = projectionPath z x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [before,ih,projectionPath]
theorem sameForecast (d : Input) : projected d = projectionMean d := by
  funext z
  simp only [projected,projectionMean,sameProjection]
-- Reference uses free initial/receipt/ending/lost variables, with the state
-- read at the start of each period. t is an ordering date; t+τ its receipt.
structure Ledger where
  I : Orders
  J : Orders
  L : Orders
def seen (d : Input) (q : Orders) (b : Ledger) (w : Path) (t k : ℕ) :=
  if k = 0 then b.I w t else if k < d.τ then q w (t+k) else 0
def operates (d : Input) (A : Rule) (q : Orders) (b : Ledger) :=
  (∀ t, Measurable (A t)) ∧ ∀ w : Path, (∀ k, 0 ≤ w k) →
    b.I w 0 = 0 ∧ (∀ t < d.τ, q w t = 0) ∧ ∀ t,
      b.J w t = max (b.I w t - w t) 0 ∧ b.L w t = max (w t - b.I w t) 0 ∧
      b.I w (t+1) = b.J w t + q w (t+1) ∧
      q w (t+d.τ) = A t (seen d q b w t) ∧ 0 ≤ q w (t+d.τ)
def charge (d : Input) (b : Ledger) (w : Path) (t : ℕ) := d.h*b.J w t+d.p*b.L w t

theorem eliminate (d : Input) (A : Rule) (q : Orders) (b : Ledger)
    (h : operates d A q b) :
    executes d q A ∧ rate d (charge d b) = rate d (fee d q) := by
  have hh (w : Path) (hw : ∀ k, 0 ≤ w k) (t : ℕ) : b.I w t = stock q w t := by
    obtain ⟨h0,_,hh⟩ := h.2 w hw
    induction t with
    | zero => exact h0
    | succ t ih => rw [(hh t).2.2.1,(hh t).1,ih,stock]
  constructor
  · refine ⟨h.1,?_⟩
    intro w hw
    obtain ⟨_,h0,he⟩ := h.2 w hw
    refine ⟨h0,?_⟩
    intro t
    have hr : seen d q b w t = review d q w t := by
      funext k
      simp only [seen,review,hh w hw]
    rw [← hr]
    exact (he t).2.2.2
  unfold rate
  apply congrArg (fun f : ℕ → ℝ≥0∞ => Filter.limsup f Filter.atTop)
  funext n
  apply lintegral_congr_ae
  filter_upwards [support d] with w hw
  have he (t : ℕ) : charge d b w t = fee d q w t := by
    unfold charge fee ending lost
    rw [((h.2 w hw).2.2 t).1,((h.2 w hw).2.2 t).2.1,hh w hw]
  simp only [he]

def ledgers (d : Input) (pil : Bool) :=
  {c | ∃ A q b, (pil = true → ∃ u : ℝ, 0 ≤ u ∧
    A = fun _ z => max (u-projected d z) 0) ∧ operates d A q b ∧ rate d (charge d b) = c}
theorem allRules (d : Input) (pil : Bool) : ledgers d pil = costs d pil := by
  ext c
  simp only [ledgers,Set.mem_setOf_eq,sameForecast]
  constructor
  · rintro ⟨A,q,b,hp,ho,rfl⟩
    obtain ⟨h1,h2⟩ := eliminate d A q b ho
    exact ⟨A,q,hp,h1,h2.symm⟩
  rintro ⟨A,q,hp,ho,rfl⟩
  let b : Ledger := ⟨stock q,ending q,lost q⟩
  refine ⟨A,q,b,hp,⟨ho.1,?_⟩,rfl⟩
  intro w hw
  exact ⟨rfl,(ho.2 w hw).1,fun t => ⟨rfl,rfl,rfl,(ho.2 w hw).2 t⟩⟩
theorem bothInfima (d : Input) :
    sInf (ledgers d false) = values d false ∧ sInf (ledgers d true) = values d true ∧
    sInf (ledgers d false) ≤ sInf (ledgers d true) := by
  rw [allRules,allRules]
  exact ⟨rfl,rfl,comparison d⟩
#print axioms sameProjection
#print axioms sameForecast
#print axioms eliminate
#print axioms allRules
#print axioms bothInfima
end Search519
end



namespace Search519
open MeasureTheory Set
open scoped ENNReal
abbrev ReviewRule (d : Input) := ℕ → (Fin d.τ → ℝ) → ℝ
def slots (d : Input) (w : Path) : Fin d.τ → ℝ := fun i => w i.val
def pad (d : Input) (s : Fin d.τ → ℝ) : Path :=
  fun i => if h : i < d.τ then s ⟨i,h⟩ else 0
def finiteRules (d : Input) (a : ReviewRule d) :=
  ∀ t, Measurable (a t) ∧ ∀ z, (∀ i, 0 ≤ z i) → 0 ≤ a t z
def observes (d : Input) (a : ReviewRule d) (q : Orders) :=
  finiteRules d a ∧ ∀ w : Path, (∀ k, 0 ≤ w k) →
    (∀ t < d.τ, q w t = 0) ∧
    ∀ t, q w (t+d.τ) = a t (slots d (review d q w t))
theorem padReview (d : Input) (q : Orders) (w : Path) (t : ℕ) :
    pad d (slots d (review d q w t)) = review d q w t := by
  funext i
  by_cases h : i < d.τ
  · simp [pad,slots,h]
  have h0 : i ≠ 0 := fun hi => h (by rw [hi];exact d.positive)
  simp [pad,h,review,h0]
theorem observedNN (d : Input) (q : Orders) (w : Path)
    (hq : ∀ t, 0 ≤ q w t) (t : ℕ) : ∀ i, 0 ≤ slots d (review d q w t) i := by
  have h : 0 ≤ stock q w t := by
    cases t with
    | zero => simp [stock]
    | succ t => exact add_nonneg (le_max_right _ _) (hq _)
  intro i
  unfold slots review
  split
  · exact h
  split
  · exact hq _
  · exact le_rfl
theorem finiteToFull (d : Input) (a : ReviewRule d) (q : Orders) (ho : observes d a q) :
    executes d q (fun t z => a t (slots d z)) := by
  have hm : Measurable (slots d) := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  refine ⟨fun t => (ho.1 t).1.comp hm,?_⟩
  intro w hw
  obtain ⟨hz,h⟩ := ho.2 w hw
  have hp := d.positive
  have nn (s : ℕ) : 0 ≤ q w s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases hs : s < d.τ
      · rw [hz _ hs]
      let t := s-d.τ
      have e : t+d.τ=s := by dsimp [t]; omega
      have he := h t
      rw [e] at he
      rw [he]
      apply (ho.1 t).2
      intro i
      have hi := i.isLt
      have hn (r : ℕ) (hr : r < s) : 0 ≤ stock q w r := by
        cases r with
        | zero => simp [stock]
        | succ r => exact add_nonneg (le_max_right _ _) (ih _ hr)
      unfold slots review
      split
      · exact hn _ (by omega)
      · exact ih _ (by omega)
  exact ⟨hz,fun t => ⟨h t,nn _⟩⟩
def finiteCosts (d : Input) (pil : Bool) :=
  {c | ∃ (a : ReviewRule d) (q : Orders),
    (pil = true → ∃ u : ℝ, 0 ≤ u ∧ ∀ t z, a t z = max (u-projected d (pad d z)) 0) ∧
    observes d a q ∧ rate d (fee d q) = c}
theorem allFinite (d : Input) :
    finiteCosts d false = ledgers d false := by
  rw [allRules]
  ext c
  constructor
  · rintro ⟨a,q,_,h,hc⟩
    exact ⟨_,q,by simp [selection],finiteToFull d a q h,hc⟩
  rintro ⟨A,q,_,h,hc⟩
  have hm : Measurable (pad d) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < d.τ
    · simp only [pad,dif_pos hi]; exact measurable_pi_apply _
    · simp only [pad,dif_neg hi]; exact measurable_const
  refine ⟨fun t z => max (A t (pad d z)) 0,q,by simp,⟨?_,?_⟩,hc⟩
  · exact fun t => ⟨((h.1 t).comp hm).max measurable_const,fun _ _ => le_max_right _ _⟩
  intro w hw
  obtain ⟨hz,ha⟩ := h.2 w hw
  exact ⟨hz,fun t => by dsimp only;rw [padReview,← (ha t).1,max_eq_left (ha t).2]⟩

theorem finiteMean (d : Input) (z : Path) :
    projected d (pad d (slots d z)) = projectionMean d z := by
  rw [sameForecast]
  unfold projectionMean
  have h (x : Path) (k : ℕ) (hk : k < d.τ) :
      projectionPath (pad d (slots d z)) x k = projectionPath z x k := by
    induction k with
    | zero => simp only [projectionPath,pad,slots,dif_pos d.positive]
    | succ k ih =>
      rw [projectionPath,projectionPath,ih (by omega)]
      simp only [pad,dif_pos hk,slots]
  have hp := d.positive
  simp only [fun x => h x (d.τ-1) (by omega)]
theorem targetFinite (d : Input) :
    finiteCosts d true = ledgers d true := by
  rw [allRules]
  ext c
  constructor
  · rintro ⟨a,q,sel,h,hc⟩
    obtain ⟨u,hu,e⟩ := sel rfl
    refine ⟨_,q,?_,finiteToFull d a q h,hc⟩
    intro _
    refine ⟨u,hu,?_⟩
    funext t z
    exact (e t (slots d z)).trans (by rw [finiteMean];rfl)
  rintro ⟨A,q,sel,h,hc⟩
  obtain ⟨u,hu,rfl⟩ := sel rfl
  have hm : Measurable (pad d) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i < d.τ
    · simp only [pad,dif_pos hi]; exact measurable_pi_apply _
    · simp only [pad,dif_neg hi]; exact measurable_const
  refine ⟨fun t z => target d u t (pad d z),q,?_,⟨?_,?_⟩,hc⟩
  · intro _
    exact ⟨u,hu,fun t z => by simp only [target,sameForecast]⟩
  · exact fun t => ⟨(h.1 t).comp hm,fun _ _ => le_max_right _ _⟩
  intro w hw
  obtain ⟨hz,ha⟩ := h.2 w hw
  exact ⟨hz,fun t => by dsimp only;rw [padReview];exact (ha t).1⟩
#print axioms finiteMean
#print axioms targetFinite
#print axioms padReview
#print axioms observedNN
#print axioms finiteToFull
#print axioms allFinite
end Search519
