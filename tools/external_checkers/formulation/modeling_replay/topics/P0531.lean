import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace P0531
noncomputable section
abbrev T := ℝ≥0
variable {Ω : Type*} [MeasurableSpace Ω]
abbrev Path := T → ℝ
abbrev Control (Ω : Type*) := (T → Ω → ℝ) × (T → Ω → ℝ)
abbrev Typed (Ω : Type*) := (T → Ω → ℝ≥0) × (T → Ω → ℝ≥0)

/-- (dY) denotes the same discounted Stieltjes convention in the two
literal cost rows. Quantifying over this common operation proves the result
also when the source resolves changes on individual discontinuity points
via Riemann–Stieltjes instead of a specified cumulative measure. -/
structure Data (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  lead : T
  pos : 0 < lead
  discount : ℝ
  costUp : ℝ
  costDown : ℝ
  holding : ℝ → ℝ
  init : T → ℝ
  W : T → Ω → ℝ
  info : T → MeasurableSpace Ω
  law : @Measure Ω mΩ
  clock : Measure T
  inc : Path → ℝ≥0∞

def path (f : T → Ω → ℝ) (w : Ω) : Path := fun t => f t w

def erase (q : Typed Ω) : Control Ω :=
  (fun t w => q.1 t w,fun t w => q.2 t w)

def Nonneg (p : Control Ω) : Prop :=
  (∀ t w, 0 ≤ p.1 t w) ∧ (∀ t w, 0 ≤ p.2 t w)

def Mon (p : Control Ω) : Prop :=
  (∀ w, Monotone (fun t => p.1 t w)) ∧ (∀ w, Monotone (fun t => p.2 t w))

def Adapt (d : Data Ω) (p : Control Ω) : Prop :=
  ∀ t, @Measurable Ω ℝ (d.info t) _ (p.1 t) ∧ @Measurable Ω ℝ (d.info t) _ (p.2 t)

def finiteAmount (d : Data Ω) (p : Control Ω) : Prop :=
  (∫⁻ w, (d.inc (path p.1 w) + d.inc (path p.2 w)) ∂d.law) < ⊤

def admissible (d : Data Ω) (p : Control Ω) : Prop :=
  Nonneg p ∧ Mon p ∧ Adapt d p ∧ finiteAmount d p

def toTyped (p : Control Ω) (h : Nonneg p) : Typed Ω :=
  (fun t w => ⟨p.1 t w,h.1 t w⟩,fun t w => ⟨p.2 t w,h.2 t w⟩)

theorem erased (p : Control Ω) (h : Nonneg p) : erase (toTyped p h) = p := by
  cases p; rfl

def atLead (d : Data Ω) (f : T → Ω → ℝ) (s : T) (w : Ω) : ℝ :=
  if d.lead ≤ s then f (s - d.lead) w else 0

def initialProfile (d : Data Ω) (p : Control Ω) (u : T) (w : Ω) : ℝ :=
  d.init u - p.2 0 w + if d.lead ≤ u then p.1 0 w else 0

def profile (d : Data Ω) (p : Control Ω) (t u : T) (w : Ω) : ℝ :=
  if t = 0 then initialProfile d p u w else
    d.init (t + min u d.lead) + atLead d p.1 (t + min u d.lead) w - p.2 t w + d.W t w

def onHand (d : Data Ω) (p : Control Ω) (t : T) (w : Ω) : ℝ :=
  if t = 0 then d.init 0 - p.2 0 w else d.init t + atLead d p.1 t w - p.2 t w + d.W t w

theorem stock (d : Data Ω) (p : Control Ω) (t : T) (w : Ω) :
    profile d p t 0 w = onHand d p t w := by
  simp [profile,onHand,initialProfile,not_le_of_gt d.pos]

def bill (d : Data Ω) (stockPath : Path) (up down : Path) : ℝ :=
  (∫ t, Real.exp (-d.discount * t) * d.holding (stockPath t) ∂d.clock) +
    (d.costUp * (d.inc up).toReal + d.costDown * (d.inc down).toReal)

def refCost (d : Data Ω) (p : Control Ω) : ℝ :=
  ∫ w, bill d (fun t => profile d p t 0 w) (path p.1 w) (path p.2 w) ∂d.law

def candidateCost (d : Data Ω) (q : Typed Ω) : ℝ :=
  ∫ w, bill d (fun t => onHand d (erase q) t w)
    (path (erase q).1 w) (path (erase q).2 w) ∂d.law

theorem sameBill (d : Data Ω) (q : Typed Ω) : candidateCost d q = refCost d (erase q) := by
  simp only [candidateCost,refCost,stock]

def typedAdmissible (d : Data Ω) (q : Typed Ω) : Prop :=
  Mon (erase q) ∧ Adapt d (erase q) ∧ finiteAmount d (erase q)

theorem typedIff (d : Data Ω) (q : Typed Ω) : typedAdmissible d q ↔ admissible d (erase q) := by
  have h : Nonneg (erase q) := ⟨fun t w => (q.1 t w).2, fun t w => (q.2 t w).2⟩
  simp [admissible,typedAdmissible,h]

/-- The graph includes the chosen physical control processes, not only the
numeric optimum. In particular initial upward adjustments enter at u=lead whereas
initial removals affect the entire on-hand profile immediately. -/
theorem harness (d : Data Ω) (p : Control Ω) (v : ℝ) :
    (∃ q : Typed Ω, erase q = p ∧ typedAdmissible d q ∧ candidateCost d q = v) ↔
      admissible d p ∧ refCost d p = v := by
  constructor
  · rintro ⟨q,rfl,h,hv⟩; exact ⟨(typedIff d q).mp h,(sameBill d q).symm.trans hv⟩
  · rintro ⟨h,hv⟩
    let q := toTyped p h.1
    have e : erase q = p := erased _ _
    exact ⟨q,e,(typedIff d q).mpr (e ▸ h),(sameBill d q).trans (e ▸ hv)⟩

/-- The cumulative-pair formulation used by DeepSeek has the correct
individual-policy cost before the returned objective row refers to its infimum. -/
theorem individualCost (d : Data Ω) (p : Control Ω) :
    refCost d p = ∫ w, bill d (fun t => onHand d p t w) (path p.1 w) (path p.2 w) ∂d.law := by
  simp only [refCost,stock]


/-- For flat cumulative totals an immediate adjustment of a counts the
unit-discount initial atom, independently of Brownian sample path. -/
def unitOrder (a : ℝ) : Control Ω := (fun _ _ => a,fun _ _ => 0)

theorem constantPolicy (d : Data Ω) [IsProbabilityMeasure d.law] (a : ℝ) (ha : 0 ≤ a)
    (atomRule : ∀ b : ℝ, 0 ≤ b → d.inc (fun _ => b) = ENNReal.ofReal b) :
    admissible d (unitOrder a) := by
  refine ⟨⟨fun _ _ => ha,fun _ _ => le_rfl⟩,⟨fun _ _ _ _ => le_rfl,fun _ _ _ _ => le_rfl⟩,
    fun _ => ⟨measurable_const,measurable_const⟩,?_⟩
  have ea : ∀ w : Ω, d.inc (path (fun _ _ => a) w) = ENNReal.ofReal a := fun _ => atomRule a ha
  have ez : ∀ w : Ω, d.inc (path (fun _ _ => (0:ℝ)) w) = 0 := fun _ => (atomRule 0 le_rfl).trans (by simp)
  simp [finiteAmount,unitOrder,ea,ez]

theorem constantCost (d : Data Ω) [IsProbabilityMeasure d.law] (a : ℝ) (ha : 0 ≤ a)
    (atomRule : ∀ b : ℝ, 0 ≤ b → d.inc (fun _ => b) = ENNReal.ofReal b)
    (zeroHolding : d.holding = fun _ => 0) (upOne : d.costUp = 1) :
    refCost d (unitOrder a) = a := by
  have ea : ∀ w : Ω, d.inc (path (fun _ _ => a) w) = ENNReal.ofReal a := fun _ => atomRule a ha
  have ez : ∀ w : Ω, d.inc (path (fun _ _ => (0:ℝ)) w) = 0 := fun _ => (atomRule 0 le_rfl).trans (by simp)
  simp [refCost,bill,zeroHolding,upOne,unitOrder,ea,ez,ENNReal.toReal_ofReal ha]

/-- Exact difference of the two interpretations of the output row. The
nested infimum gives the correct value but a constant external objective
cannot rank the policy selected by the outer decision variable. -/
theorem outerObjectiveLosesOptimizer (d : Data Ω) [IsProbabilityMeasure d.law]
    (atomRule : ∀ b : ℝ, 0 ≤ b → d.inc (fun _ => b) = ENNReal.ofReal b)
    (zeroHolding : d.holding = fun _ => 0) (upOne : d.costUp = 1) (reported : ℝ) :
    (admissible d (unitOrder 0) ∧ admissible d (unitOrder 1)) ∧
    refCost d (unitOrder 0) < refCost d (unitOrder 1) ∧
    (∀ p : Control Ω, admissible d p →
      (fun _ : Control Ω => reported) (unitOrder 1) ≤ (fun _ : Control Ω => reported) p) := by
  exact ⟨⟨constantPolicy d _ le_rfl atomRule,constantPolicy d _ zero_le_one atomRule⟩,
   (by rw [constantCost d _ le_rfl atomRule zeroHolding upOne,
           constantCost d _ zero_le_one atomRule zeroHolding upOne]; norm_num),
   fun _ _ => le_rfl⟩
#print axioms outerObjectiveLosesOptimizer

#print axioms harness
#print axioms individualCost
end
end P0531

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
namespace P0531
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- At every partition of a fixed finite interval, the signed incremental
charge is the linear combination of the two separate physical sums, even
when a unit price is negative. Initial atoms are charged at weight one. -/
theorem signedPartition
    {ι : Type*} (s : Finset ι) (discount up down : ι → ℝ)
    (ku kd u0 d0 : ℝ) :
    (ku*u0 + kd*d0) + ∑ i ∈ s, discount i * (ku * up i + kd * down i) =
      ku * (u0 + ∑ i ∈ s, discount i * up i) +
      kd * (d0 + ∑ i ∈ s, discount i * down i) := by
  rw [mul_add ku, mul_add kd, Finset.mul_sum, Finset.mul_sum, ← add_assoc]
  have eq : (∑ i ∈ s, discount i * (ku * up i + kd * down i)) =
      (∑ i ∈ s, ku * (discount i * up i)) + ∑ i ∈ s, kd * (discount i * down i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [eq]; ring

/-- Both partition refinement and the subsequent horizon limit are instances
of this theorem. Validity does not require any sign for the two unit prices. -/
theorem signedLimit {ι : Type*} {F : Filter ι} {up down charged : ι → ℝ}
    {a b : ℝ} (ku kd : ℝ) (eq : ∀ i, charged i = ku * up i + kd * down i)
    (hu : Tendsto up F (𝓝 a)) (hd : Tendsto down F (𝓝 b)) :
    Tendsto charged F (𝓝 (ku*a+kd*b)) := by
  have eqf : charged = fun i => ku * up i + kd * down i := funext eq
  rw [eqf]
  exact (tendsto_const_nhds.mul hu).add (tendsto_const_nhds.mul hd)

def CodexAttains (d : Data Ω) (p : Control Ω) (v : ℝ) : Prop :=
  (∀ t, @Measurable Ω ℝ (d.info t) _ (p.1 t) ∧ @Measurable Ω ℝ (d.info t) _ (p.2 t)) ∧
    (∀ s t, s ≤ t → ∀ w, (0 ≤ p.1 s w ∧ p.1 s w ≤ p.1 t w) ∧
      (0 ≤ p.2 s w ∧ p.2 s w ≤ p.2 t w)) ∧ finiteAmount d p ∧
    (∫ w, bill d (fun t => onHand d p t w) (path p.1 w) (path p.2 w) ∂d.law) = v

theorem codex (d : Data Ω) (p : Control Ω) (v : ℝ) :
    CodexAttains d p v ↔ admissible d p ∧ refCost d p = v := by
  constructor
  · rintro ⟨hA,hM,fin,hv⟩
    refine ⟨⟨⟨fun t w => (hM t t le_rfl w).1.1,fun t w => (hM t t le_rfl w).2.1⟩,
      ⟨fun w s t st => (hM s t st w).1.2,fun w s t st => (hM s t st w).2.2⟩,hA,fin⟩,
      (individualCost d p).trans hv⟩
  · rintro ⟨⟨hN,hM,hA,fin⟩,hv⟩
    exact ⟨hA,fun s t st w => ⟨⟨hN.1 s w,hM.1 w st⟩,⟨hN.2 s w,hM.2 w st⟩⟩,
       fin,(individualCost d p).symm.trans hv⟩

theorem codexLowerBounds (d : Data Ω) (bound : ℝ) :
    (∀ p v, CodexAttains d p v → bound ≤ v) ↔
    (∀ p, admissible d p → bound ≤ refCost d p) := by
  constructor
  · intro h p hp; exact h p _ ((codex _ _ _).mpr ⟨hp,rfl⟩)
  · intro h p v hv; obtain ⟨hp,eq⟩ := (codex _ _ _).mp hv
    exact eq ▸ h p hp
#print axioms signedPartition
#print axioms signedLimit
#print axioms codex
#print axioms codexLowerBounds
end
end P0531
open MeasureTheory Set
open scoped NNReal ENNReal
namespace P0531
noncomputable section
abbrev Increments (Ω : Type*) := (Ω → Measure T) × (Ω → Measure T)
def Cum {Ω : Type*} (p : Control Ω) (m : Increments Ω) : Prop :=
  (∀ w t, m.1 w (Iic t) = ENNReal.ofReal (p.1 t w)) ∧
  (∀ w t, m.2 w (Iic t) = ENNReal.ofReal (p.2 t w))
theorem uniqueIncrement (u v : Measure T) (y : T → ℝ)
    (hu : ∀ t, u (Iic t) = ENNReal.ofReal (y t))
    (hv : ∀ t, v (Iic t) = ENNReal.ofReal (y t)) : u = v := by
  apply Measure.ext_of_generateFrom_of_iUnion (range (Iic : T → Set T)) (fun n : ℕ => Iic (n:T))
  · exact (BorelSpace.measurable_eq (α := T)).trans (borel_eq_generateFrom_Iic T)
  · exact isPiSystem_Iic
  · apply eq_univ_of_forall
    intro t
    rcases exists_nat_ge t with ⟨n,hn⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  · exact fun n => ⟨n,rfl⟩
  · intro n; rw [hu]; exact ENNReal.ofReal_ne_top
  · rintro _ ⟨t,rfl⟩; rw [hu,hv]
theorem sameIncrements {Ω : Type*} (p : Control Ω) (a b : Increments Ω)
    (ha : Cum p a) (hb : Cum p b) : a = b := by
  apply Prod.ext <;> funext w
  · exact uniqueIncrement _ _ _ (ha.1 w) (hb.1 w)
  · exact uniqueIncrement _ _ _ (ha.2 w) (hb.2 w)
theorem intervals (u : Measure T) (y : T → ℝ)
    (hu : ∀ t, u (Iic t) = ENNReal.ofReal (y t)) :
    u {0} = ENNReal.ofReal (y 0) ∧
    ∀ a b, a < b → u (Ioc a b) = ENNReal.ofReal (y b) - ENNReal.ofReal (y a) := by
  constructor
  · have e : Iic (0:T) = {0} := by
      ext1 t
      change t ≤ 0 ↔ t = 0
      exact ⟨fun ht => le_antisymm ht (zero_le _), fun ht => ht ▸ le_rfl⟩
    rw [← e,hu]
  · intro a b h
    rw [← Iic_diff_Iic,measure_diff (Iic_subset_Iic.mpr h.le) measurableSet_Iic,hu,hu]
    rw [hu]; exact ENNReal.ofReal_ne_top

variable {Ω : Type*} [MeasurableSpace Ω]
def disc (g : ℝ) (m : Measure T) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (-g*t)) ∂m
def delivered (d : Data Ω) (p : Control Ω) (m : Increments Ω) : Prop :=
  Nonneg p ∧ Mon p ∧ Adapt d p ∧ Cum p m ∧
    (∫⁻ w, disc d.discount (m.1 w) + disc d.discount (m.2 w) ∂d.law) < ⊤
def charge (d : Data Ω) (m : Increments Ω) (stock : T → Ω → ℝ) : ℝ :=
  ∫ w, ((∫ t, Real.exp (-d.discount*t)*d.holding (stock t w) ∂d.clock)
    + d.costUp * (disc d.discount (m.1 w)).toReal
    + d.costDown * (disc d.discount (m.2 w)).toReal) ∂d.law
/-- The input interprets counts through time t literally, including deliveries at t:
m are the underlying physical quantities. The manuscript explicitly lists their
measures. The equivalence compares the existential bookkeeping witnesses with
each and every physical witness and keeps the complete observed/decided policy. -/
theorem gptPhysical (d : Data Ω) (p : Control Ω) (m : Increments Ω)
    (recorded : Cum p m) (v : ℝ) :
    (∃ n, delivered d p n ∧ charge d n (onHand d p) = v) ↔
     delivered d p m ∧ charge d m (fun t => profile d p t 0) = v := by
  have es : (fun t => profile d p t 0) = onHand d p := by
    funext t w; exact stock d p t w
  rw [es]
  constructor
  · rintro ⟨n,hn,hv⟩
    have he := sameIncrements p n m hn.2.2.2.1 recorded
    subst n; exact ⟨hn,hv⟩
  · rintro ⟨hm,hv⟩; exact ⟨m,hm,hv⟩
#print axioms intervals
#print axioms gptPhysical
end
end P0531

#print axioms P0531.sameIncrements
open Real Set Filter MeasureTheory
open scoped ENNReal
namespace P0531Discount
noncomputable section
def density (g t : ℝ) := g * exp (-(g*t))
def weight (g t : ℝ) := ENNReal.ofReal (density g t)
theorem tail (g s : ℝ) (hg : 0<g) :
    (∫⁻ t in Ici s, weight g t) = ENNReal.ofReal (exp (-(g*s))) := by
  have he : (∫ t in Ioi s, density g t) = exp (-(g*s)) := by
    simp only [density,integral_mul_left]
    rw [integral_comp_mul_left_Ioi (fun t => exp (-t)) s hg,integral_exp_neg_Ioi]
    simp [smul_eq_mul,← mul_assoc,hg.ne']
  have hi : IntegrableOn (density g) (Ioi s) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (exp_ne_zero _) he.symm
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=volume) (a:=s))]
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal hi,he]
  exact ae_of_all _ fun t => mul_nonneg hg.le (exp_pos _).le
def kernel (g s t : ℝ) : ℝ≥0∞ := if s ≤ t then weight g t else 0
theorem columns (g t : ℝ) (m : Measure ℝ) :
    (∫⁻ s, kernel g s t ∂m) = weight g t * m (Iic t) := by
  have e : (fun s => kernel g s t) = (Iic t).indicator (fun _ => weight g t) := by
    funext s; simp [kernel,Set.indicator,Set.mem_Iic]
  rw [e,lintegral_indicator _ measurableSet_Iic,set_lintegral_const]
theorem rows (g s : ℝ) (hg : 0 < g) :
    (∫⁻ t, kernel g s t) = ENNReal.ofReal (exp (-(g*s))) := by
  have e : kernel g s = (Ici s).indicator (weight g) := by
    funext t; simp [kernel,Set.indicator]
  rw [e,lintegral_indicator _ measurableSet_Ici,tail _ _ hg]
/-- Exact Tonelli identity, valid even with an infinite discounted amount or
an atom at time zero. Taking m to be the original increments supported on
[0,infinity) makes the integrand on the right zero before the horizon. -/
theorem integrationByParts (m : Measure ℝ) [SFinite m] (g : ℝ) (hg : 0<g) :
     (∫⁻ s, ENNReal.ofReal (exp (-(g*s))) ∂m) = ∫⁻ t, weight g t * m (Iic t) := by
  have hk : Measurable (Function.uncurry (kernel g)) := by
    change Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then weight g p.2 else 0)
    apply Measurable.ite (measurableSet_le measurable_fst measurable_snd) _ measurable_const
    unfold weight density
    apply ENNReal.measurable_ofReal.comp; fun_prop
  calc
    _ = ∫⁻ s, ∫⁻ t, kernel g s t ∂volume ∂m := by simp_rw [rows _ _ hg]
    _ = ∫⁻ t, ∫⁻ s, kernel g s t ∂m ∂volume := lintegral_lintegral_swap hk.aemeasurable
    _ = _ := by simp_rw [columns]
#print axioms integrationByParts
end
end P0531Discount

open Filter MeasureTheory Set
open scoped Topology
namespace P0531Holding
noncomputable section
def slope (x : ℝ) := Real.sqrt (min x 1)
def h (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, slope t
theorem slope_cont : Continuous slope := Real.continuous_sqrt.comp (continuous_id.min continuous_const)
theorem dh (x : ℝ) : HasDerivAt h (slope x) x :=
  intervalIntegral.integral_hasDerivAt_right (slope_cont.intervalIntegrable ..)
    slope_cont.stronglyMeasurable.stronglyMeasurableAtFilter slope_cont.continuousAt
theorem first : deriv h = slope := funext fun x => (dh x).deriv
theorem slopeBound (x : ℝ) : |deriv h x| ≤ 1 := by
  rw [first,slope,abs_of_nonneg (Real.sqrt_nonneg _)]
  simpa using (Real.sqrt_le_sqrt (min_le_right x (1:ℝ)))
theorem cv : ConvexOn ℝ univ h := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (dh x).differentiableAt)
  rw [first]; exact fun _ _ e => Real.sqrt_le_sqrt (min_le_min_right _ e)
theorem atZero : h 0 = 0 := by simp [h]
theorem positive (x : ℝ) : 0 ≤ h x := by
  by_cases hx : 0 ≤ x
  · exact intervalIntegral.integral_nonneg hx (fun _ _ => Real.sqrt_nonneg _)
  · have hzero : (∫ t in x..0, slope t) = ∫ _ in x..0, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (le_of_not_ge hx)] at ht
      exact Real.sqrt_eq_zero_of_nonpos ((min_le_left _ _).trans ht.2)
    rw [h,intervalIntegral.integral_symm,hzero]; simp
theorem pieces : ContDiffOn ℝ 2 h (Iio 0) ∧ ContDiffOn ℝ 2 h (Ioo 0 1) ∧
    ContDiffOn ℝ 2 h (Ioi 1) := by
  have df : Differentiable ℝ h := fun x => (dh x).differentiableAt
  have ctwo (s : Set ℝ) (hs : IsOpen s) (H : ContDiffOn ℝ 1 slope s) : ContDiffOn ℝ 2 h s := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=1) hs).mpr
    exact ⟨df.differentiableOn, first ▸ H⟩
  constructor
  · apply ctwo _ isOpen_Iio; apply (contDiffOn_const (c:=(0:ℝ))).congr
    intro x hx
    exact Real.sqrt_eq_zero_of_nonpos ((min_le_left _ _).trans (le_of_lt hx))
  constructor
  · apply ctwo _ isOpen_Ioo
    have hh : ContDiffOn ℝ 1 Real.sqrt (Ioo 0 1) := fun x hx => (Real.contDiffAt_sqrt (n:=1) hx.1.ne').contDiffWithinAt
    apply hh.congr
    intro x hx; simp [slope,min_eq_left hx.2.le]
  · apply ctwo _ isOpen_Ioi; apply (contDiffOn_const (c:=(1:ℝ))).congr
    intro x hx; change (1:ℝ)<x at hx; simp [slope,min_eq_right hx.le]
theorem second {x : ℝ} (hx : x ∈ Ioo 0 1) : deriv (deriv h) x = 1 / (2*Real.sqrt x) := by
  rw [first]
  apply HasDerivAt.deriv
  apply (Real.hasDerivAt_sqrt hx.1.ne').congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx.2] with y hy
  simp [slope,min_eq_left hy.le]
theorem unboundedRight (ε M : ℝ) (he : 0 < ε) (hM : 0 < M) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ x < 1 ∧ M < deriv (deriv h) x := by
  let u := min (min (ε/2) (1/2)) (1/(4*(M+1)))
  have hu : 0 < u := by dsimp [u]; positivity
  have hue : u ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hu1 : u ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have huM : u ≤ 1/(4*(M+1)) := min_le_right _ _
  have hx : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (show 0 ≤ 1-u by linarith)]
  have hp : 0 < u^2 := sq_pos_of_pos hu
  have hsmall : u^2 < 1 := by linarith
  refine ⟨u^2,hp,by linarith,hsmall,?_⟩
  rw [second ⟨hp,hsmall⟩,Real.sqrt_sq hu.le,lt_div_iff (by positivity : 0 < 2*u)]
  have heq := (le_div_iff (by positivity : 0 < 4*(M+1))).mp huM
  nlinarith

theorem noRightLimit (a : ℝ) : ¬ Tendsto (deriv (deriv h)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  intro hlim
  let M := |a|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have haM : a < M := by dsimp [M]; linarith [le_abs_self a]
  have hnb : {x | deriv (deriv h) x < M} ∈ 𝓝[>] (0:ℝ) := hlim (gt_mem_nhds haM)
  obtain ⟨ε,he,hsub⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp hnb
  obtain ⟨x,hx,he',_,hbig⟩ := unboundedRight ε M he hM
  exact (not_lt_of_ge (le_of_lt hbig)) (hsub ⟨hx,he'⟩)
#print axioms noRightLimit
#print axioms pieces
#print axioms unboundedRight
#print axioms positive
#print axioms cv
#print axioms slopeBound
end
end P0531Holding
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace P0531Gemini
noncomputable section
abbrev T := P0531.T
abbrev Proc (Ω : Type*) := T → Ω → ℝ
/-- The candidate explicitly requires this of the second derivative at every
breakpoint, in addition to the requirements for h and h'. -/
def RequiredSecond (f : ℝ → ℝ) : Prop :=
  ∃ B : Set ℝ, LocallyFinite (fun b : B => ({(b:ℝ)} : Set ℝ)) ∧
    ContDiffOn ℝ 2 f Bᶜ ∧
    ∀ b ∈ B, ∃ v : ℝ, Tendsto (deriv (deriv f)) (𝓝[>] b) (𝓝 v)
theorem rejectedEveryPartition : ¬ RequiredSecond P0531Holding.h := by
  rintro ⟨B,loc,d2,lim⟩
  by_cases hz : (0:ℝ) ∈ B
  · obtain ⟨v,hv⟩ := lim 0 hz
    exact P0531Holding.noRightLimit v hv
  · have hclosed : IsClosed B := by
      have union : (⋃ b : B, ({(b:ℝ)} : Set ℝ)) = B := by
        ext1 x
        simp only [mem_iUnion,mem_singleton_iff]
        exact ⟨fun ⟨b,eb⟩ => eb ▸ b.2, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
      rw [← union]
      exact loc.isClosed_iUnion fun _ => isClosed_singleton
    have d1 : ContDiffOn ℝ 1 (deriv P0531Holding.h) Bᶜ :=
      d2.deriv_of_isOpen hclosed.isOpen_compl (by norm_num)
    have c := d1.continuousOn_deriv_of_isOpen hclosed.isOpen_compl (by norm_num)
    have hc := (c 0 (show (0:ℝ) ∈ Bᶜ from hz)).continuousAt (hclosed.isOpen_compl.mem_nhds hz)
    exact P0531Holding.noRightLimit _ (hc.tendsto.mono_left nhdsWithin_le_nhds)
variable {Ω : Type*} [MeasurableSpace Ω]
def cumulative (y : Proc Ω) (w : Ω) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (y t.toNNReal w) else 0
def Physical (y : Proc Ω) (m : Ω → Measure ℝ) : Prop :=
  ∀ w t, m w (Iic t) = cumulative y w t
def refAmount (g : ℝ) (ν : Measure ℝ) := ∫⁻ s, ENNReal.ofReal (Real.exp (-(g*s))) ∂ν
def gemAmount (g : ℝ) (y : Proc Ω) (w : Ω) :=
  ∫⁻ t, P0531Discount.weight g t * cumulative y w t
theorem sf (y : Proc Ω) (m : Ω → Measure ℝ) (hp : Physical y m) (w : Ω) : SigmaFinite (m w) := by
  apply Measure.sigmaFinite_of_countable (countable_range (fun n : ℕ => Iic (n:ℝ)))
  · rintro _ ⟨n,rfl⟩; rw [hp w]; simp [cumulative]
  · rw [sUnion_range]
    apply eq_univ_of_forall
    intro x; exact mem_iUnion.mpr (exists_nat_ge x)
theorem amountMatches (g : ℝ) (hg : 0<g) (y : Proc Ω) (m : Ω → Measure ℝ) (hp : Physical y m) (w : Ω) :
    refAmount g (m w) = gemAmount g y w := by
  letI := sf y m hp w
  unfold refAmount gemAmount
  rw [P0531Discount.integrationByParts (m w) g hg]
  simp_rw [hp w]
def summable (d : P0531.Data Ω) (up down : Ω → ℝ≥0∞) : Prop :=
  (∫⁻ w, up w + down w ∂d.law) < ⊤
def cost (d : P0531.Data Ω) (stock : T → Ω → ℝ) (up down : Ω → ℝ≥0∞) : ℝ :=
  ∫ w, ((∫ t, Real.exp (-d.discount*t)*d.holding (stock t w) ∂d.clock) +
         d.costUp*(up w).toReal + d.costDown*(down w).toReal) ∂d.law
def admissible (d : P0531.Data Ω) (p : P0531.Control Ω) (up down : Ω → ℝ≥0∞) : Prop :=
  P0531.Nonneg p ∧ P0531.Mon p ∧ P0531.Adapt d p ∧ summable d up down
/-- On any common holding-cost input the full policy-cost graph agrees. Since
stock can affect all future holding costs, this proves equality after evolving
the entire profile and separately charging both signed adjustment streams. -/
theorem sameGraph (d : P0531.Data Ω) (hg : 0<d.discount) (p : P0531.Control Ω)
    (a b : Ω → Measure ℝ) (ha : Physical p.1 a) (hb : Physical p.2 b) (v : ℝ) :
    (admissible d p (fun w => refAmount d.discount (a w)) (fun w => refAmount d.discount (b w)) ∧
     cost d (fun t => P0531.profile d p t 0) (fun w => refAmount d.discount (a w)) (fun w => refAmount d.discount (b w))=v) ↔
    (admissible d p (gemAmount d.discount p.1) (gemAmount d.discount p.2) ∧
     cost d (P0531.onHand d p) (gemAmount d.discount p.1) (gemAmount d.discount p.2)=v) := by
  have eu : (fun w => refAmount d.discount (a w)) = gemAmount d.discount p.1 := funext (amountMatches _ hg _ _ ha)
  have ed : (fun w => refAmount d.discount (b w)) = gemAmount d.discount p.2 := funext (amountMatches _ hg _ _ hb)
  have es : (fun t => P0531.profile d p t 0) = P0531.onHand d p := by
    funext t w; exact P0531.stock d p t w
  rw [eu,ed,es]
#print axioms sameGraph
#print axioms rejectedEveryPartition
end
end P0531Gemini
