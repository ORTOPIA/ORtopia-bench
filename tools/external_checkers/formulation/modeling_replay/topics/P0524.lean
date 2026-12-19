import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Constructions.Polish
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Staffing
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {Ω I K J : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype K] [Fintype J]
variable [DecidableEq I] [DecidableEq K]
abbrev Process (Ω I : Type*) := Ω → ℝ → I → ℝ
structure Data (Ω I K J : Type*) [MeasurableSpace Ω] where
  T : ℝ
  p : Measure Ω
  pool : J → K
  cls : J → I
  mu : J → ℝ
  gamma : I → ℝ
  unitCost : K → ℝ
  abandonCost : I → ℝ
  lambda : Process Ω I
  clockA : Ω → I → ℝ → ℝ
  clockS : Ω → I → ℝ → ℝ
  clockH : Ω → I → ℝ → ℝ

def via (tag : J → I) (rate : J → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, (if tag j=i then rate j else 0)*x j
theorem incidence (tag : J → I) (r x : J → ℝ) (i : I) :
    via tag r x i = ∑ j ∈ Finset.univ.filter (fun j => tag j=i), r j*x j := by
  simp [via,Finset.sum_filter,ite_mul]
def eqsum (tag : J → I) (x : J → ℝ) (i : I) := via tag (fun _ => 1) x i
def arrivals (d : Data Ω I K J) : Process Ω I := fun w t i =>
  d.clockA w i (∫ s in Set.Icc 0 t, d.lambda w s i)
def complete (d : Data Ω I K J) (x : Process Ω J) : Process Ω I := fun w t i =>
  d.clockS w i (∫ s in Set.Icc 0 t, via d.cls d.mu (x w s) i)
def abandon (d : Data Ω I K J) (q : Process Ω I) : Process Ω I := fun w t i =>
  d.clockH w i (∫ s in Set.Icc 0 t, d.gamma i*q w s i)
abbrev Hist (I : Type*) (t : ℝ) := {s : ℝ // s ∈ Set.Icc 0 t} → I → Fin 4 → ℝ
def history (d : Data Ω I K J) (s h : Process Ω I) (t : ℝ) (w : Ω) : Hist I t :=
  fun a i k => if k=0 then d.lambda w a i else if k=1 then arrivals d w a i
    else if k=2 then s w a i else h w a i
def adapted (d : Data Ω I K J) (x : Process Ω J) (s h : Process Ω I) : Prop :=
  ∀ t, t ∈ Set.Icc 0 d.T → @Measurable Ω (J → ℝ) (MeasurableSpace.comap (history d s h t) inferInstance) inferInstance (fun w => x w t)
def balances (d : Data Ω I K J) (b : K → ℝ) (x : Process Ω J) (z q s h : Process Ω I) : Prop :=
  ∀ᵐ w ∂d.p, ∀ t ∈ Set.Icc 0 d.T,
  (∀ j, 0 ≤ x w t j) ∧ (∀ k, eqsum d.pool (x w t) k ≤ b k) ∧
  (∀ i, z w t i = arrivals d w t i - s w t i - h w t i ∧ 0≤z w t i ∧
        q w t i = z w t i - eqsum d.cls (x w t) i ∧ 0≤q w t i)
def direct (d : Data Ω I K J) (b : K → ℝ) (reg : Process Ω J → Prop)
    (x : Process Ω J) (z q : Process Ω I) : Prop :=
  (∀ k, 0≤b k) ∧ reg x ∧ adapted d x (complete d x) (abandon d q) ∧
    balances d b x z q (complete d x) (abandon d q)
def revenue (d : Data Ω I K J) (b : K → ℝ) (h : Process Ω I) :=
  (∑ k, d.unitCost k*b k) + ∑ i, d.abandonCost i*(∫ w, h w d.T i ∂d.p)

-- RCLL/L1 and nonnegativity of staffing are retained for every submitted path.
-- The path regularity predicate is common, arbitrary and unchanged by the elimination
-- of auxiliary counting and queue processes. No property of a control is assumed here.
theorem whole (d : Data Ω I K J) (b : K → ℝ) (reg : Process Ω J → Prop)
   (x : Process Ω J) (v : ℝ) :
   (∃ z q, direct d b reg x z q ∧ v=revenue d b (abandon d q)) ↔
   ∃ z q s h, (∀ k,0≤b k) ∧ reg x ∧
    (∀ w t i, s w t i = d.clockS w i (∫ a in Set.Icc 0 t, via d.cls d.mu (x w a) i)) ∧
    (∀ w t i, h w t i = d.clockH w i (∫ a in Set.Icc 0 t, d.gamma i*q w a i)) ∧
    adapted d x s h ∧ balances d b x z q s h ∧
    v = (∑ k, d.unitCost k*b k) + ∑ i, d.abandonCost i*(∫ w, h w d.T i ∂d.p) := by
  constructor
  · rintro ⟨z,q,⟨hb,hr,hm,hbals⟩,rfl⟩
    exact ⟨z,q,complete d x,abandon d q,hb,hr,fun _ _ _ => rfl,fun _ _ _ => rfl,hm,hbals,rfl⟩
  · rintro ⟨z,q,s,h,hb,hr,hs,hh,hm,hbals,hv⟩
    have es : s=complete d x := funext (fun w => funext (fun t => funext (hs w t)))
    have eh : h=abandon d q := funext (fun w => funext (fun t => funext (hh w t)))
    subst s; subst h
    exact ⟨z,q,⟨hb,hr,hm,hbals⟩,hv⟩
theorem compensator (d : Data Ω I K J) (b : K → ℝ) (q : Process Ω I)
   (identity : ∀ i, (∫ w, abandon d q w d.T i ∂d.p) = ∫ w, (∫ a in Set.Icc 0 d.T, d.gamma i*q w a i) ∂d.p) :
   revenue d b (abandon d q) = (∑ k, d.unitCost k*b k) +
      ∑ i, d.abandonCost i*(∫ w, (∫ a in Set.Icc 0 d.T, d.gamma i*q w a i) ∂d.p) := by
   simp [revenue,identity]
theorem lowerBounds {A : Type*} {X : A → Type*} (admiss : (a:A) → X a → Prop)
  (score : (a:A) → X a → ℝ) (v:ℝ) :
  (∀ a x, admiss a x → v≤score a x) ↔
   ∀ u : Σ a, X a, admiss u.1 u.2 → v≤score u.1 u.2 := by
   constructor
   · exact fun h u => h u.1 u.2
   · exact fun h a x => h ⟨a,x⟩
#print axioms whole
#print axioms incidence
#print axioms compensator
#print axioms lowerBounds
theorem zeroInitial {tag:J→I} (x : J → ℝ) (nonneg : ∀ j,0≤x j)
  (allzero : ∀ i,eqsum tag x i=0) : ∀ j, x j=0 := by
  intro j
  have go : x j ≤ ∑ a ∈ Finset.univ.filter (fun a => tag a = tag j), (1:ℝ)*x a := by
    simpa only [one_mul] using (Finset.single_le_sum (f:=x)
      (fun a _ => nonneg a) (show j∈Finset.univ.filter (fun a => tag a=tag j) by simp))
  have e := allzero (tag j)
  rw [eqsum,incidence] at e
  exact le_antisymm (e ▸ go) (nonneg j)
theorem scorePushforward {E : Type*} [MeasurableSpace E] (p : Measure Ω)
    (path : Ω → E) (hm : Measurable path) (count : E → ℝ) (hc : Measurable count) :
    (∫ e, count e ∂p.map path) = ∫ w, count (path w) ∂p :=
  integral_map hm.aemeasurable hc.aestronglyMeasurable
theorem costAtZero (d : Data Ω I K J) (b : K→ℝ) (h : Process Ω I)
    (init : ∀ w i, h w d.T i=0) : revenue d b h=∑ k, d.unitCost k*b k := by simp [revenue,init]
#print axioms zeroInitial
#print axioms scorePushforward
#print axioms costAtZero
theorem expectedSum (p : Measure Ω) (f : I → Ω → ℝ) (c : I → ℝ)
   (h : ∀ i, Integrable (f i) p) :
   (∫ w, ∑ i, c i * f i w ∂p) = ∑ i, c i * (∫ w, f i w ∂p) := by
  rw [integral_finset_sum _ (fun i _ => (h i).const_mul (c i))]
  simp only [integral_mul_left]
theorem noActivities [IsEmpty J] (d : Data Ω I K J) (x : Process Ω J) (w : Ω) (s : ℝ) (i : I) :
    via d.cls d.mu (x w s) i=0 ∧ eqsum d.cls (x w s) i=0 := by simp [via,eqsum]
#print axioms expectedSum
#print axioms noActivities
open Set Filter Topology
def regular (f : ℝ → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t,∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
theorem timeChange (N A : ℝ→ℝ) (clock : Monotone N) (right : ∀ t,ContinuousWithinAt N (Ici t) t)
    (hA : Continuous A) (mon : Monotone A) : regular (N ∘ A) := by
  constructor
  · intro t
    apply (right (A t)).comp (hA.continuousAt.continuousWithinAt)
    exact fun _ h => mon h
  · intro t
    exact ⟨_,(clock.comp mon).tendsto_nhdsWithin_Iio t⟩
theorem regularSub {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) : regular (fun t => f t-g t) := by
  constructor
  · exact fun t => (hf.1 t).sub (hg.1 t)
  · intro t
    obtain ⟨a,ha⟩ := hf.2 t
    obtain ⟨b,hb⟩ := hg.2 t
    exact ⟨a-b,ha.sub hb⟩
theorem regularSum {A : Type*} [Fintype A] (f : A → ℝ → ℝ) (hf : ∀ a, regular (f a)) :
    regular (fun t => ∑ a, f a t) := by
  constructor
  · exact fun t => tendsto_finset_sum _ (fun a _ => (hf a).1 t)
  · intro t
    let val := fun a => Classical.choose ((hf a).2 t)
    exact ⟨∑ a, val a,tendsto_finset_sum _ (fun a _ => Classical.choose_spec ((hf a).2 t))⟩
theorem integerBalance (f s h : ℕ) (hn : 0≤(f:ℝ)-s-h) : ∃ z:ℕ, (z:ℝ)=(f:ℝ)-s-h := by
  have hnn : 0≤(h:ℝ) := by positivity
  have hs : s≤f := by exact_mod_cast (by linarith : (s:ℝ) ≤ f)
  have hh : h ≤ f-s := by
    have hreal : (h:ℝ) ≤ (↑(f-s):ℝ) := by rw [Nat.cast_sub hs]; linarith
    exact_mod_cast hreal
  exact ⟨f-s-h, by rw [Nat.cast_sub hh,Nat.cast_sub hs]⟩
#print axioms timeChange
#print axioms regularSub
#print axioms regularSum
#print axioms integerBalance
theorem initialBalances (tag : J → I) {x : J → ℝ} {z q f s h : I → ℝ}
    (hn : ∀ j, 0 ≤ x j)
    (zero : ∀ i, f i = 0 ∧ s i = 0 ∧ h i = 0)
    (balance : ∀ i, z i = f i - s i - h i ∧ 0 ≤ z i ∧
      q i = z i - eqsum tag x i ∧ 0 ≤ q i) :
    (∀ i, z i=0 ∧ q i=0) ∧ (∀ j, x j=0) := by
  have hz (i : I) : z i = 0 := by
    rw [(balance i).1,(zero i).1,(zero i).2.1,(zero i).2.2]; ring
  have hsum (i : I) : 0 ≤ eqsum tag x i := by
    rw [eqsum,incidence]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg zero_le_one (hn a))
  have he (i : I) : eqsum tag x i = 0 := by
    have hq := (balance i).2.2
    linarith [hsum i,hz i,hq.1,hq.2]
  exact ⟨fun i => ⟨hz i,by simpa [hz i,he i] using (balance i).2.2.1⟩,
    zeroInitial x hn he⟩
theorem terminalIntegrable (p : Measure Ω) (f h : Ω → ℝ) (hf : Integrable f p)
    (hm : AEStronglyMeasurable h p) (data : ∀ᵐ w ∂p, 0 ≤ h w ∧ h w ≤ f w) :
    Integrable h p := by
  apply hf.mono' hm
  filter_upwards [data] with w hw
  simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2
theorem optimalPair {B A : Type*} (ok : B → A → Prop) (cost : B → A → ℝ) (b : B) (x : A) :
  (ok b x ∧ ∀ b' x', ok b' x' → cost b x ≤ cost b' x') ↔
  (ok b x ∧ (∀ x', ok b x' → cost b x ≤ cost b x') ∧
   (∀ b', ∀ x', ok b' x' → cost b x ≤ cost b' x')) := by
  exact ⟨fun ⟨h,lb⟩ => ⟨h,lb b,lb⟩, fun ⟨h,_,lb⟩ => ⟨h,lb⟩⟩
theorem negativeStaffing : (∀ bound : ℝ, ∃ b : ℝ, 0 ≤ b ∧ -b < bound) ∧
  ¬ ∃ b : ℝ, 0 ≤ b ∧ ∀ t : ℝ, 0 ≤ t → -b ≤ -t := by
  constructor
  · intro bound
    refine ⟨|bound|+1,by linarith [abs_nonneg bound],?_⟩
    linarith [neg_le_abs bound]
  · rintro ⟨b,hb,hm⟩
    have h := hm (b+1) (by linarith)
    linarith
#print axioms initialBalances
#print axioms terminalIntegrable
#print axioms optimalPair
#print axioms negativeStaffing
end
end Staffing


open Filter MeasureTheory Set Topology
noncomputable section
namespace StaffingFeedback
def tag (n : ℕ) (t : ℝ) : ℕ := ⌈max 0 t * (n:ℝ)⌉₊
def grid (n : ℕ) (t : ℝ) : ℝ := (tag n t : ℝ)/(n:ℝ)
theorem approach (t : ℝ) (ht : 0≤t) : Tendsto (fun n => grid n t) atTop (𝓝[≥] t) := by
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · simpa [grid,tag,max_eq_right ht,Function.comp_def] using
      (tendsto_nat_ceil_mul_div_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change t ≤ (tag n t : ℝ)/(n:ℝ)
    have hpos : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    rw [le_div_iff hpos]; simpa [tag,max_eq_right ht] using Nat.le_ceil (t*(n:ℝ))
theorem eventuallyBefore (t s : ℝ) (ht : 0 ≤ t) (h : t < s) :
    ∀ᶠ n in atTop, grid n t < s :=
  (tendsto_nhds_of_tendsto_nhdsWithin (approach t ht)).eventually (eventually_lt_nhds h)
variable {H W : Type*} [MeasurableSpace H]
def recover (sample : ℕ → ℕ → H → ℝ) (h : H) (t : ℝ) :=
  limsup (fun n => sample n (tag n t) h) atTop
theorem measurableRecover (sample : ℕ → ℕ → H → ℝ) (hm : ∀ n k, Measurable (sample n k)) :
    Measurable (fun x : H × ℝ => recover sample x.1 x.2) := by
  apply measurable_limsup
  intro n
  have m : Measurable (fun x : H × ℕ => sample n x.2 x.1) := measurable_from_prod_countable (hm n)
  exact m.comp (measurable_fst.prod_mk (Nat.measurable_ceil.comp ((measurable_const.max measurable_snd).mul_const (n:ℝ))))
theorem actual (hist : W → H) (X : W → ℝ → ℝ) (sample : ℕ → ℕ → H → ℝ)
    (matched : ∀ n k w, sample n k (hist w) = X w ((k:ℝ)/(n:ℝ)))
    (right : ∀ w t, 0 ≤ t → ContinuousWithinAt (X w) (Ici t) t) (w : W) (t : ℝ) (ht : 0 ≤ t) :
    recover sample (hist w) t = X w t := by
  unfold recover
  simp only [matched]
  exact ((right w t ht).tendsto.comp (approach t ht)).limsup_eq
theorem agreeBefore (sample : ℕ → ℕ → H → ℝ) (h h' : H) (s t : ℝ) (ht : 0≤t) (hbefore : t<s)
    (agree : ∀ (n k : ℕ), (k:ℝ)/(n:ℝ) < s → sample n k h = sample n k h') :
    recover sample h t = recover sample h' t := by
  apply limsup_congr
  filter_upwards [eventuallyBefore t s ht hbefore] with n hn
  exact agree n _ hn
-- All section evaluations of the canonical clock are Borel; right continuity gives Borel random-time evaluation.
theorem jointClock (X : H → ℝ → ℝ) (fixed : ∀ u, Measurable (fun x => X x u))
    (right : ∀ x t, 0≤t → ContinuousWithinAt (X x) (Ici t) t) :
    Measurable (fun x : H × ℝ => X x.1 (max 0 x.2)) := by
  let sample : ℕ → ℕ → H → ℝ := fun n k h => X h ((k:ℝ)/(n:ℝ))
  have aux := measurableRecover sample (fun n k => fixed _)
  have pmap : Measurable (fun x : H × ℝ => (x.1, max 0 x.2)) := measurable_fst.prod_mk (measurable_const.max measurable_snd)
  have comp := aux.comp pmap
  convert comp using 1
  funext x
  exact (actual id X sample (fun _ _ _ => rfl) right x.1 (max 0 x.2) (le_max_left _ _)).symm
#print axioms measurableRecover
#print axioms actual
#print axioms agreeBefore
#print axioms jointClock
end StaffingFeedback
end
namespace PrimitiveControl
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω H U : Type*} [MeasurableSpace H] [MeasurableSpace U] [MeasurableSingletonClass U]
-- Membership of every observed measurable event is constant on each history fiber.
theorem noExtraCoin (h : Ω → H) (x : Ω → U)
    (hx : @Measurable Ω U (MeasurableSpace.comap h inferInstance) _ x)
    (a b : Ω) (e : h a=h b) : x a=x b := by
  obtain ⟨B,hB,pre⟩ := hx (MeasurableSet.singleton (x a))
  have ha : a ∈ h ⁻¹' B := by rw [pre]; exact rfl
  have hb : b ∈ h ⁻¹' B := by change h b∈B; rwa [← e]
  rw [pre] at hb
  exact hb.symm
-- A finite event list includes simultaneous events by allowing multiple coordinates
-- to increment at one timestamp. It can be enlarged by padding either path with zero jumps.
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
abbrev Obs (I : Type*) := (I × Bool) → ℕ
def countAt (E : Finset ℝ) (marks : ℝ → Obs I) (t : ℝ) : Obs I :=
  fun i => ∑ u ∈ E.filter (· ≤ t), marks u i
def visible (C : ℝ → Obs I) (t : ℝ) : ℝ → Obs I :=
  fun s => if 0≤s ∧ s≤t then C s else 0
def rawRate (classOf : J → I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ)
    (t : ℝ) (c : Obs I) (a : J→ℝ) (k : I×Bool) : ℝ :=
  if k.2 then gamma k.1*(arr t k.1 - (c (k.1,false):ℝ) - (c (k.1,true):ℝ) -
      ∑ j : J, if classOf j=k.1 then a j else 0)
  else ∑ j : J, if classOf j=k.1 then mu j*a j else 0

-- On impossible off-support histories raw queues can be negative. Bound the rate by
-- the available arrivals, which is exact on every admitted trajectory and supplies
-- a finite, nonnegative envelope for all auxiliary candidate paths.
def ceiling (classOf : J→I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) (t:ℝ) (k:I×Bool) :=
  if k.2 then |gamma k.1| * max 0 (arr t k.1)
  else ∑ j:J, if classOf j=k.1 then |mu j| * max 0 (arr t k.1) else 0
theorem ceilingNonnegative (classOf : J→I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) (t:ℝ) (k:I×Bool) :
    0≤ceiling classOf mu gamma arr t k := by
  unfold ceiling
  split
  · exact mul_nonneg (abs_nonneg _) (le_max_left _ _)
  · apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (abs_nonneg _) (le_max_left _ _)
    · exact le_rfl
def rate (classOf : J→I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ)
    (t : ℝ) (c : Obs I) (a : J→ℝ) (k:I×Bool) :=
  min (ceiling classOf mu gamma arr t k) (max 0 (rawRate classOf mu gamma arr t c a k))
theorem boundedAuxiliary (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) (t:ℝ)
    (c : Obs I) (a:J→ℝ) (k:I×Bool) :
    0≤rate tag mu gamma arr t c a k ∧ rate tag mu gamma arr t c a k≤ceiling tag mu gamma arr t k :=
  ⟨le_min (ceilingNonnegative tag mu gamma arr t k) (le_max_left _ _),min_le_left _ _⟩
theorem legalRate (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) (t:ℝ)
    (c : Obs I) (a:J→ℝ) (k:I×Bool) (hm : ∀j,0≤mu j) (hg : ∀i,0≤gamma i)
    (ha : ∀j, a j ∈ Icc (0:ℝ) (arr t (tag j)))
    (hq : ∀i, arr t i-(c (i,false):ℝ)-(c (i,true):ℝ)-(∑j:J,if tag j=i then a j else 0)∈
      Icc 0 (arr t i)) :
    rate tag mu gamma arr t c a k = rawRate tag mu gamma arr t c a k := by
  have hbounds : 0 ≤ rawRate tag mu gamma arr t c a k ∧
      rawRate tag mu gamma arr t c a k ≤ ceiling tag mu gamma arr t k := by
    unfold rawRate ceiling
    split
    · simp only [abs_of_nonneg (hg _)]
      exact ⟨mul_nonneg (hg _) (hq _).1,
        mul_le_mul_of_nonneg_left ((hq _).2.trans (le_max_right _ _)) (hg _)⟩
    · constructor
      · exact Finset.sum_nonneg (fun j _ => by split <;> first | exact mul_nonneg (hm j) (ha j).1 | exact le_rfl)
      · apply Finset.sum_le_sum
        intro j _
        split
        · rename_i h
          rw [abs_of_nonneg (hm j)]
          exact mul_le_mul_of_nonneg_left ((ha j).2.trans (by rw [h];exact le_max_right _ _)) (hm j)
        · simp_all
  exact (show min _ (max 0 _) = _ by rw [max_eq_right hbounds.1,min_eq_right hbounds.2])
#print axioms boundedAuxiliary
#print axioms legalRate

-- Realized integral clocks for both service completions and abandonments.
-- Rationals are not used; Lebesgue integration with Ico differs from [0,t] at one null point.
def operates (E : Finset ℝ) (marks : ℝ → Obs I) (T : ℝ)
    (feedback : ℝ → (ℝ → Obs I) → J→ℝ)
    (N : I×Bool → ℝ → ℕ) (classOf : J → I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) :=
  ∀ t, t∈Icc (0:ℝ) T → ∀ k, countAt E marks t k =
    N k (∫ s in Ico 0 t, rate classOf mu gamma arr s (countAt E marks s)
      (feedback s (visible (countAt E marks) s)) k)
-- Every discrepancy up to t is present at an earlier/equal marked time.
theorem eventWitness (E : Finset ℝ) (a b : ℝ→Obs I) (t : ℝ)
    (hne : countAt E a t ≠ countAt E b t) :
    ∃ u∈E,u≤t ∧ countAt E a u ≠ countAt E b u := by
  let F := E.filter (·≤t)
  by_cases hempty : F.Nonempty
  · let u := F.max' hempty
    have umem : u∈F := Finset.max'_mem _ _
    have hfil : E.filter (·≤u) = F := by
      ext x
      constructor
      · intro hx
        have hu := Finset.mem_filter.mp umem
        obtain ⟨he,leu⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨he,leu.trans hu.2⟩
      · intro hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,Finset.le_max' F x hx⟩
    refine ⟨u,(Finset.mem_filter.mp umem).1,(Finset.mem_filter.mp umem).2,?_⟩
    change (fun i => ∑ j ∈ E.filter (· ≤ u), a j i) ≠ (fun i => ∑ j ∈ E.filter (· ≤ u), b j i)
    rw [hfil]
    exact hne
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hempty
    exfalso
    apply hne
    unfold countAt
    change (fun i => ∑ u ∈ F, a u i) = (fun i => ∑ u ∈ F, b u i)
    simp [hz]
-- First-disagreement argument; the two candidate solutions use the very same feedback,
-- arrival/intensity path (fixed throughout), and original Poisson clocks.
theorem pathwiseUnique (E : Finset ℝ) (e0 : ∀u∈E, (0:ℝ)≤u) (a b : ℝ→Obs I) (T : ℝ)
    (fb : ℝ → (ℝ → Obs I) → J→ℝ) (N : I×Bool → ℝ → ℕ) (tag : J→I)
    (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ)
    (ha : operates E a T fb N tag mu gamma arr) (hb : operates E b T fb N tag mu gamma arr) :
    ∀ t, t∈Icc (0:ℝ) T → countAt E a t = countAt E b t := by
  intro t ht
  by_contra hn
  let D := E.filter (fun u => u≤t ∧ countAt E a u ≠ countAt E b u)
  obtain ⟨u,ue,ut,un⟩ := eventWitness E a b t hn
  have dne : D.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨ue,ut,un⟩⟩
  let v := D.min' dne
  have vm := Finset.mem_filter.mp (Finset.min'_mem D dne)
  have vv : v∈Icc (0:ℝ) T := ⟨e0 _ vm.1,vm.2.1.trans ht.2⟩
  have before : ∀s<v, countAt E a s = countAt E b s := by
    intro s hs
    by_contra h
    obtain ⟨w,we,ws,wn⟩ := eventWitness E a b s h
    have wm : w∈D := Finset.mem_filter.mpr ⟨we,ws.trans (hs.le.trans vm.2.1),wn⟩
    exact (not_lt_of_ge (Finset.min'_le D w wm)) (ws.trans_lt hs)
  have fbPast : ∀ s<v, visible (countAt E a) s = visible (countAt E b) s := by
    intro s hs; funext y
    by_cases hy : 0≤y ∧ y≤s
    · simp only [visible,if_pos hy,before y (hy.2.trans_lt hs)]
    · simp [visible,hy]
  apply vm.2.2
  funext k
  rw [ha v vv k,hb v vv k]
  congr 1
  apply setIntegral_congr measurableSet_Ico
  intro s hs
  dsimp only
  rw [fbPast s hs.2,before s hs.2]

-- Construct a Borel history feedback with no hidden coin, rather than merely
-- postulating a common nonanticipative policy. Rational thresholds separate reals.
def cuts (x : ℝ) : ℚ → ℝ := fun r => if x<(r:ℝ) then 1 else 0
theorem measurableCuts : Measurable cuts := by
  apply measurable_pi_lambda
  intro r
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
theorem cutsInjective : Function.Injective cuts := by
  intro x y he
  have ltImpossible (x y : ℝ) (h : cuts x=cuts y) (hxy : x<y) : False := by
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hxy
    have h' := congrFun h r
    norm_num [cuts,hr,not_lt_of_ge hr'.le] at h'
  exact le_antisymm (le_of_not_gt fun h => ltImpossible y x he.symm h) (le_of_not_gt fun h => ltImpossible x y he h)
theorem feedbackReal (obs : Ω→H) (x : Ω→ℝ)
    (hx : @Measurable Ω ℝ (MeasurableSpace.comap obs inferInstance) _ x) :
    ∃ g : H→ℝ, Measurable g ∧ ∀w,g (obs w)=x w := by
  have lifts (r : ℚ) : ∃ B : Set H, MeasurableSet B ∧ obs ⁻¹' B = x ⁻¹' Iio (r:ℝ) :=
    hx measurableSet_Iio
  choose B hm he using lifts
  let c : H → ℚ → ℝ := fun h r => if h∈B r then 1 else 0
  have hc : Measurable c := measurable_pi_lambda _ (fun r => measurable_const.ite (hm r) measurable_const)
  obtain ⟨decode,hd,hdec⟩ := (measurableCuts.measurableEmbedding cutsInjective).exists_measurable_extend
    (g:=id) measurable_id (fun _ => inferInstance)
  refine ⟨decode ∘ c,hd.comp hc,?_⟩
  intro w
  have h : c (obs w)=cuts (x w) := by
    funext r
    have hr : obs w∈B r ↔ x w < (r:ℝ) := by
      change w∈obs ⁻¹' B r ↔ w∈x ⁻¹' Iio ↑r
      rw [he r]
    simp [c,cuts,hr]
  change decode (c (obs w))=x w
  rw [h]; exact congrFun hdec _
theorem canonicalSection {P Y : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (G : Set (P×Y))
    (hm : MeasurableSet G) (unique : ∀ p a b, (p,a)∈G → (p,b)∈G → a=b) :
    ∃ f:P→Y, Measurable f ∧ ∀ p y, (p,y)∈G → f p=y := by
  letI := hm.standardBorel
  let proj : G→P := fun z => z.1.1
  have hd : Measurable proj := measurable_fst.comp measurable_subtype_coe
  have hi : Function.Injective proj := by
    intro a b he
    change a.val.1 = b.val.1 at he
    apply Subtype.ext
    apply Prod.ext he
    exact unique a.val.1 a.val.2 b.val.2 a.2 (by rw [he]; exact b.2)
  have hy : Measurable (fun a:G => a.1.2) := measurable_snd.comp measurable_subtype_coe
  obtain ⟨f,hf,h⟩ := (hd.measurableEmbedding hi).exists_measurable_extend hy (fun _ => inferInstance)
  exact ⟨f,hf,fun p y hp => congrFun h (⟨(p,y),hp⟩ : G)⟩

-- Every required physical clock count is checked at the terminal time and at
-- countably many rational times. Right continuity of integer-valued paths, written
-- here in its exact locally constant form, entails every intervening equation.
theorem denseClock {P : Type*} [MeasurableSpace P]
    (T : ℝ) (f g : ℝ→P→ℕ)
    (mf : ∀ t, Measurable (f t)) (mg : ∀t,Measurable (g t))
    (stable : ∀ t<T, ∀ p, ∃ s, t<s ∧ ∀ u∈Ioo t s, f u p=f t p ∧ g u p=g t p) :
    MeasurableSet {p | ∀t∈Icc (0:ℝ) T, f t p=g t p} := by
  by_cases hT : T<0
  · have h : Icc (0:ℝ) T = ∅ := Icc_eq_empty (not_le.mpr hT)
    simp [h]
  have eq : {p | ∀t∈Icc (0:ℝ) T, f t p=g t p} =
      {p | f T p=g T p} ∩ ⋂ q : {r:ℚ // (r:ℝ)∈Icc (0:ℝ) T}, {p | f q.1 p=g q.1 p} := by
    ext p
    constructor
    · intro h; exact ⟨h T ⟨le_of_not_gt hT,le_rfl⟩,Set.mem_iInter.mpr (fun q => h _ q.2)⟩
    · intro h t ht
      rcases lt_or_eq_of_le ht.2 with hlt|he
      · obtain ⟨s,hs,loc⟩ := stable t hlt p
        obtain ⟨q,ql,qh⟩ := exists_rat_btwn (lt_min hs hlt)
        have atq := loc _ ⟨ql,qh.trans_le (min_le_left _ _)⟩
        have qt : (q:ℝ)∈Icc (0:ℝ) T := ⟨ht.1.trans ql.le,(qh.trans_le (min_le_right _ _)).le⟩
        exact atq.1.symm.trans ((Set.mem_iInter.mp h.2 ⟨q,qt⟩).trans atq.2)
      · simpa [he] using h.1
  rw [eq]
  exact (measurableSet_eq_fun_of_countable (mf _) (mg _)).inter (MeasurableSet.iInter (fun q => measurableSet_eq_fun_of_countable (mf _) (mg _)))
theorem integratedClockMeasurable {P : Type*} [MeasurableSpace P]
    (t : ℝ) (rate : P×ℝ→ℝ) (h : Measurable rate) (N : P×ℝ→ℕ) (hn : Measurable N) :
    Measurable (fun p => N (p,∫ u in Ico 0 t, rate (p,u))) := by
  have hi : Measurable (fun p => ∫ u in Ico 0 t, rate (p,u)) :=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ico 0 t))).measurable
  exact hn.comp (measurable_id.prod_mk hi)

-- Transfer the entire joint path distribution, not merely expected total counts.
-- The equations for a candidate marked path are tested on the exact grid established
-- by denseClock. P contains intensity and raw clocks; Y the normalized marked histories.
theorem canonicalBehavior {P Y O : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace O]
    (T : ℝ) (F G : ℕ → ℝ → P×Y → ℕ)
    (mf : ∀i t,Measurable (F i t)) (mg : ∀i t,Measurable (G i t))
    (regular : ∀i t, t<T → ∀w, ∃s,t<s ∧ ∀u∈Ioo t s,F i u w=F i t w ∧ G i u w=G i t w)
    (unique : ∀p y z, (∀i t,t∈Icc (0:ℝ) T → F i t (p,y)=G i t (p,y)) →
        (∀i t,t∈Icc (0:ℝ) T → F i t (p,z)=G i t (p,z)) → y=z)
    (μ : Measure O) (primitive : O→P) (used : O→Y) (hp : Measurable primitive)
    (works : ∀ᵐ w ∂μ, ∀i t,t∈Icc (0:ℝ) T → F i t (primitive w,used w)=G i t (primitive w,used w)) :
    ∃ chosen : P→Y, Measurable chosen ∧ (∀ᵐ w ∂μ,chosen (primitive w)=used w) ∧
      μ.map (fun w => (primitive w, used w)) =
      (μ.map primitive).map (fun p => (p,chosen p)) := by
  let graph : Set (P×Y) := ⋂ i:ℕ, {w | ∀t∈Icc (0:ℝ) T, F i t w=G i t w}
  have hg : MeasurableSet graph := MeasurableSet.iInter fun i =>
    denseClock T (F i) (G i) (mf i) (mg i) (regular i)
  obtain ⟨chosen,hm,h⟩ := canonicalSection graph hg (fun p y z a b =>
    unique p y z (Set.mem_iInter.mp a) (Set.mem_iInter.mp b))
  have ha : ∀ᵐ w ∂μ, chosen (primitive w)=used w :=
    works.mono (fun w hw => h _ _ (Set.mem_iInter.mpr hw))
  refine ⟨chosen,hm,ha,?_⟩
  have hm2 : Measurable (fun p:P => (p,chosen p)) := measurable_id.prod_mk hm
  rw [Measure.map_map hm2 hp]
  apply Measure.map_congr
  exact ha.mono (fun w e => by dsimp; rw [e])

def padded (E : Finset ℝ) (a : ℝ→Obs I) : ℝ→Obs I :=
  fun t => if t∈E then a t else 0
theorem enlarge (E U : Finset ℝ) (h : E⊆U) (a : ℝ→Obs I) (t : ℝ) :
    countAt E a t = countAt U (padded E a) t := by
  funext i
  unfold countAt
  calc
    _ = ∑ u ∈ E.filter (·≤t), padded E a u i := by
      apply Finset.sum_congr rfl
      intro u hu
      simp [padded,(Finset.mem_filter.mp hu).1]
    _ = _ := by
      apply Finset.sum_subset
      · intro u hu
        exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
      · intro u hu hne
        have hn : u ∉ E := fun he => hne (Finset.mem_filter.mpr ⟨he,(Finset.mem_filter.mp hu).2⟩)
        simp [padded,hn]
def rhs {P Y : Type*} (trace : Y→ℝ→Obs I) (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ)
   (f : P→ℝ→I→ℝ) (clock : P→I×Bool→ℝ→ℕ) (fb : P→ℝ→(ℝ→Obs I)→J→ℝ)
   (k : I×Bool) (t : ℝ) (z : P×Y) : ℕ :=
   clock z.1 k (∫ s in Ico 0 t, rate tag mu gamma (f z.1) s (trace z.2 s)
     (fb z.1 s (visible (trace z.2) s)) k)
-- Here Y is a standard Borel representation of the actual finite marked count paths.
-- Its two conditions are representational: the marking is finite and a trajectory
-- is determined by its evaluations. No unique-solution assumption is needed.
theorem canonicalNative {P Y O : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace O]
    (T : ℝ) (trace : Y → ℝ → Obs I) (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ)
    (f : P→ℝ→I→ℝ) (clock : P→I×Bool→ℝ→ℕ) (fb : P→ℝ→(ℝ→Obs I)→J→ℝ)
    (decode : ℕ→I×Bool) (surj : Function.Surjective decode)
    (finiteTrace : ∀ y, ∃ E : Finset ℝ, (∀ u∈E,(0:ℝ)≤u) ∧ ∃ marks : ℝ→Obs I,
       trace y = countAt E marks)
    (determined : ∀ y z, (∀t∈Icc (0:ℝ) T,trace y t=trace z t) → y=z)
    (measTrace : ∀ k t, Measurable (fun z:P×Y => trace z.2 t k))
    (measEq : ∀ k t,Measurable (rhs trace tag mu gamma f clock fb k t))
    (regular : ∀k t,t<T → ∀z:P×Y,∃s,t<s ∧ ∀u∈Ioo t s,trace z.2 u k=trace z.2 t k ∧
      rhs trace tag mu gamma f clock fb k u z=rhs trace tag mu gamma f clock fb k t z)
    (law : Measure O) (pr : O→P) (actual : O→Y) (hp : Measurable pr)
    (works : ∀ᵐ w ∂law,∀k t,t∈Icc (0:ℝ) T → trace (actual w) t k=rhs trace tag mu gamma f clock fb k t (pr w,actual w)) :
    ∃ chosen : P→Y, Measurable chosen ∧ (∀ᵐ w ∂law,chosen (pr w)=actual w) ∧
      law.map (fun w => (pr w,actual w)) = (law.map pr).map (fun p => (p,chosen p)) := by
  apply canonicalBehavior T (fun n t z => trace z.2 t (decode n))
     (fun n => rhs trace tag mu gamma f clock fb (decode n))
     (fun n => measTrace (decode n)) (fun n => measEq (decode n))
     (fun n => regular (decode n)) _ law pr actual hp
     (works.mono (fun w hw n => hw (decode n)))
  intro p y z hy hz
  obtain ⟨A,ha,a,ea⟩ := finiteTrace y
  obtain ⟨B,hb,b,eb⟩ := finiteTrace z
  let E := A ∪ B
  have ay : trace y = countAt E (padded A a) := ea.trans (funext (enlarge A E (Finset.subset_union_left A B) a))
  have bz : trace z = countAt E (padded B b) := eb.trans (funext (enlarge B E (Finset.subset_union_right A B) b))
  have oa : operates E (padded A a) T (fb p) (clock p) tag mu gamma (f p) := by
    intro t ht k
    obtain ⟨n,rfl⟩ := surj k
    simpa only [rhs,ay] using hy n t ht
  have ob : operates E (padded B b) T (fb p) (clock p) tag mu gamma (f p) := by
    intro t ht k
    obtain ⟨n,rfl⟩ := surj k
    simpa only [rhs,bz] using hz n t ht
  apply determined y z
  rw [ay,bz]
  apply pathwiseUnique E _ _ _ T (fb p) (clock p) tag mu gamma (f p) oa ob
  intro u h
  rcases Finset.mem_union.mp h with h|h
  · exact ha u h
  · exact hb u h
def operatesGerm (E : Finset ℝ) (marks : ℝ → Obs I) (T : ℝ)
    (feedback : ℝ → (ℝ → Obs I) → J→ℝ)
    (N : I×Bool → ℝ → ℕ) (classOf : J → I) (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ) :=
  ∀ t, t∈Icc (0:ℝ) T → ∀ k, countAt E marks t k =
    N k (∫ s in Ico 0 t, rate classOf mu gamma arr s (countAt E marks s)
      (feedback s (countAt E marks)) k)

theorem pathwiseUniqueGerm (E : Finset ℝ) (e0 : ∀u∈E, (0:ℝ)≤u) (a b : ℝ→Obs I) (T : ℝ)
    (fb : ℝ → (ℝ → Obs I) → J→ℝ) (N : I×Bool → ℝ → ℕ) (tag : J→I)
    (mu : J→ℝ) (gamma : I→ℝ) (arr : ℝ→I→ℝ)
    (germ : ∀v (C C' : ℝ→Obs I), (∀s<v,C s=C' s) → ∀s<v,fb s C=fb s C')
    (ha : operatesGerm E a T fb N tag mu gamma arr) (hb : operatesGerm E b T fb N tag mu gamma arr) :
    ∀ t, t∈Icc (0:ℝ) T → countAt E a t = countAt E b t := by
  intro t ht
  by_contra hn
  let D := E.filter (fun u => u≤t ∧ countAt E a u ≠ countAt E b u)
  obtain ⟨u,ue,ut,un⟩ := eventWitness E a b t hn
  have dne : D.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨ue,ut,un⟩⟩
  let v := D.min' dne
  have vm := Finset.mem_filter.mp (Finset.min'_mem D dne)
  have vv : v∈Icc (0:ℝ) T := ⟨e0 _ vm.1,vm.2.1.trans ht.2⟩
  have before : ∀s<v, countAt E a s = countAt E b s := by
    intro s hs
    by_contra h
    obtain ⟨w,we,ws,wn⟩ := eventWitness E a b s h
    have wm : w∈D := Finset.mem_filter.mpr ⟨we,ws.trans (hs.le.trans vm.2.1),wn⟩
    exact (not_lt_of_ge (Finset.min'_le D w wm)) (ws.trans_lt hs)
  have fbPast := germ v (countAt E a) (countAt E b) before
  apply vm.2.2
  funext k
  rw [ha v vv k,hb v vv k]
  congr 1
  apply setIntegral_congr measurableSet_Ico
  intro s hs
  dsimp only
  rw [fbPast s hs.2,before s hs.2]


def rhsGerm {P Y : Type*} (trace : Y→ℝ→Obs I) (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ)
   (f : P→ℝ→I→ℝ) (clock : P→I×Bool→ℝ→ℕ) (fb : P→ℝ→(ℝ→Obs I)→J→ℝ)
   (k : I×Bool) (t : ℝ) (z : P×Y) : ℕ :=
   clock z.1 k (∫ s in Ico 0 t, rate tag mu gamma (f z.1) s (trace z.2 s)
     (fb z.1 s (trace z.2)) k)
-- Here Y is a standard Borel representation of the actual finite marked count paths.
-- Its two conditions are representational: the marking is finite and a trajectory
-- is determined by its evaluations. No unique-solution assumption is needed.
theorem canonicalNativeGerm {P Y O : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace O]
    (T : ℝ) (trace : Y → ℝ → Obs I) (tag : J→I) (mu : J→ℝ) (gamma : I→ℝ)
    (f : P→ℝ→I→ℝ) (clock : P→I×Bool→ℝ→ℕ) (fb : P→ℝ→(ℝ→Obs I)→J→ℝ)
    (germ : ∀p v (C C' : ℝ→Obs I), (∀s<v,C s=C' s) → ∀s<v,fb p s C=fb p s C')
    (decode : ℕ→I×Bool) (surj : Function.Surjective decode)
    (finiteTrace : ∀ y, ∃ E : Finset ℝ, (∀ u∈E,(0:ℝ)≤u) ∧ ∃ marks : ℝ→Obs I,
       trace y = countAt E marks)
    (determined : ∀ y z, (∀t∈Icc (0:ℝ) T,trace y t=trace z t) → y=z)
    (measTrace : ∀ k t, Measurable (fun z:P×Y => trace z.2 t k))
    (measEq : ∀ k t,Measurable (rhsGerm trace tag mu gamma f clock fb k t))
    (regular : ∀k t,t<T → ∀z:P×Y,∃s,t<s ∧ ∀u∈Ioo t s,trace z.2 u k=trace z.2 t k ∧
      rhsGerm trace tag mu gamma f clock fb k u z=rhsGerm trace tag mu gamma f clock fb k t z)
    (law : Measure O) (pr : O→P) (actual : O→Y) (hp : Measurable pr)
    (works : ∀ᵐ w ∂law,∀k t,t∈Icc (0:ℝ) T → trace (actual w) t k=rhsGerm trace tag mu gamma f clock fb k t (pr w,actual w)) :
    ∃ chosen : P→Y, Measurable chosen ∧ (∀ᵐ w ∂law,chosen (pr w)=actual w) ∧
      law.map (fun w => (pr w,actual w)) = (law.map pr).map (fun p => (p,chosen p)) := by
  apply canonicalBehavior T (fun n t z => trace z.2 t (decode n))
     (fun n => rhsGerm trace tag mu gamma f clock fb (decode n))
     (fun n => measTrace (decode n)) (fun n => measEq (decode n))
     (fun n => regular (decode n)) _ law pr actual hp
     (works.mono (fun w hw n => hw (decode n)))
  intro p y z hy hz
  obtain ⟨A,ha,a,ea⟩ := finiteTrace y
  obtain ⟨B,hb,b,eb⟩ := finiteTrace z
  let E := A ∪ B
  have ay : trace y = countAt E (padded A a) := ea.trans (funext (enlarge A E (Finset.subset_union_left A B) a))
  have bz : trace z = countAt E (padded B b) := eb.trans (funext (enlarge B E (Finset.subset_union_right A B) b))
  have oa : operatesGerm E (padded A a) T (fb p) (clock p) tag mu gamma (f p) := by
    intro t ht k
    obtain ⟨n,rfl⟩ := surj k
    simpa only [rhsGerm,ay] using hy n t ht
  have ob : operatesGerm E (padded B b) T (fb p) (clock p) tag mu gamma (f p) := by
    intro t ht k
    obtain ⟨n,rfl⟩ := surj k
    simpa only [rhsGerm,bz] using hz n t ht
  apply determined y z
  rw [ay,bz]
  apply pathwiseUniqueGerm E _ _ _ T (fb p) (clock p) tag mu gamma (f p) (germ p) oa ob
  intro u h
  rcases Finset.mem_union.mp h with h|h
  · exact ha u h
  · exact hb u h


def recoveredFeedback {P : Type*} (samples : ℕ→ℕ→P→(ℝ→Obs I)→J→ℝ)
    (p:P) (t:ℝ) (C:ℝ→Obs I) (j:J) : ℝ :=
  if 0≤t then StaffingFeedback.recover (fun n k C => samples n k p C j) C t else 0
theorem gridGerm {P : Type*} (samples : ℕ→ℕ→P→(ℝ→Obs I)→J→ℝ)
    (nativeAdapted : ∀(n k : ℕ) p (C C' : ℝ→Obs I),
       (∀t, t≤ (k:ℝ)/(n:ℝ) → C t=C' t) → samples n k p C=samples n k p C') :
    ∀p v (C C' : ℝ→Obs I), (∀s<v,C s=C' s) → ∀s<v,
      recoveredFeedback samples p s C=recoveredFeedback samples p s C' := by
  intro p v C C' before s hs
  funext j
  by_cases hp : 0≤s
  · simp only [recoveredFeedback,if_pos hp]
    apply StaffingFeedback.agreeBefore _ C C' v s hp hs
    intro n k hk
    exact congrFun (nativeAdapted n k p C C' (fun t ht => before t (ht.trans_lt hk))) j
  · simp [recoveredFeedback,hp]

-- A single full-probability history event supplies pointwise feedback simultaneously
-- for real t on the *source*. On the canonical space choose each t's raw feedback;
-- this proves raw F_t measurability without claiming a right-germ limit is adapted
-- on arbitrary paths outside the law.
theorem strictlyAdaptedRepresentative {P O Time : Type*} [MeasurableSpace O] [MeasurableSpace H]
    (law:Measure O) (pr:O→P) (hs:Time→O→H) (hc:Time→P→H) (x:Time→O→ℝ)
    (adapt : ∀t,@Measurable O ℝ (MeasurableSpace.comap (hs t) inferInstance) _ (x t))
    (same : ∀ᵐ w ∂law,∀t,hc t (pr w)=hs t w) :
    ∃ f:Time→P→ℝ, (∀t,@Measurable P ℝ (MeasurableSpace.comap (hc t) inferInstance) _ (f t)) ∧
      ∀ᵐ w ∂law,∀t,f t (pr w)=x t w := by
  choose g hm hg using fun t => feedbackReal (hs t) (x t) (adapt t)
  refine ⟨fun t => g t ∘ hc t,?_,?_⟩
  · intro t
    exact (hm t).comp (Measurable.of_comap_le le_rfl)
  · exact same.mono (fun w hw t => by change g t (hc t (pr w))=x t w;rw [hw t,hg t w])
#print axioms gridGerm
#print axioms strictlyAdaptedRepresentative

#print axioms canonicalNativeGerm
#print axioms canonicalNative

#print axioms canonicalBehavior

#print axioms denseClock
#print axioms integratedClockMeasurable

#print axioms feedbackReal
#print axioms canonicalSection

#print axioms noExtraCoin
#print axioms pathwiseUnique
end
end PrimitiveControl
open MeasureTheory Set Topology Filter
open scoped Interval
noncomputable section
namespace StaffingClockRegular
def accum (q : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t,q s
theorem increasing (q : ℝ → ℝ) (int : ∀ a b, IntervalIntegrable q volume a b)
    (pos : ∀ s, 0≤q s) : Monotone (accum q) := by
  intro a b hab
  have step := intervalIntegral.integral_add_adjacent_intervals (int 0 a) (int a b)
  have nonneg := intervalIntegral.integral_nonneg (μ:=volume) hab (fun s _ => pos s)
  unfold accum
  linarith
theorem rightClock (q : ℝ → ℝ) (int : ∀ a b, IntervalIntegrable q volume a b) (pos : ∀ s, 0≤q s)
    (N : ℝ → ℕ) (right : ∀ u, ContinuousWithinAt N (Ici u) u) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, N (accum q s) = N (accum q t) := by
  have cont : Continuous (accum q) := intervalIntegral.continuous_primitive int 0
  have mon := increasing q int pos
  have hr : Tendsto (accum q) (𝓝[≥] t) (𝓝[≥] (accum q t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨cont.continuousAt.continuousWithinAt, Filter.mem_of_superset self_mem_nhdsWithin (fun s hs => mon hs)⟩
  have here := ((right _).tendsto.comp hr).eventually (isOpen_discrete ({N (accum q t)} : Set ℕ) |>.mem_nhds (Set.mem_singleton _))
  exact here
#print axioms rightClock
end StaffingClockRegular
end
