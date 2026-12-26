
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue
noncomputable section
namespace Audit541
open MeasureTheory Set
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
structure Data (X Y A : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] where
  prior : Measure Y
  prob : IsProbabilityMeasure prior
  first : X
  allowed : X → A → Prop
  refX : Measure X
  refY : Measure Y
  sx : SigmaFinite refX
  sy : SigmaFinite refY
  q : X → Y → A → X × Y → ℝ≥0∞
  cost : X × Y × A → ℝ≥0∞
  mc : Measurable cost
  beta : ℝ≥0∞
  pos : 0 < beta
  sub : beta < 1
abbrev H (X A : Type) (n : ℕ) := (Fin n → X × A) × X
structure Rule (d : Data X Y A) where
  act : (n : ℕ) → H X A n → A
  obs : ∀ n, Measurable (act n)
  valid : ∀ n h, d.allowed h.2 (act n h)
abbrev Path (X Y A : Type) := ℕ → X × Y × A
def hist (w : Path X Y A) (n : ℕ) : H X A n :=
  (fun i => ((w i.val).1,(w i.val).2.2),(w n).1)
def next (d : Data X Y A) (s : X × Y × A) (B : Set (X × Y)) :=
  letI := d.sx
  letI := d.sy
  ∫⁻ z in B, d.q s.1 s.2.1 s.2.2 z ∂d.refX.prod d.refY
def follows (d : Data X Y A) (p : Rule d) (y : Y) (L : Measure (Path X Y A)) :=
  IsProbabilityMeasure L ∧ (∀ᵐ w ∂L, (w 0).1 = d.first ∧ (w 0).2.1 = y) ∧
  (∀ n, ∀ᵐ w ∂L, (w n).2.2 = p.act n (hist w n)) ∧
  (∀ n : ℕ, ∀ C : Set (Fin (n+1) → X × Y × A), MeasurableSet C →
    ∀ B : Set (X × Y), MeasurableSet B →
    L {w | (fun i => w (i : Fin (n+1)).val) ∈ C ∧ ((w (n+1)).1,(w (n+1)).2.1) ∈ B} =
      ∫⁻ w in {w | (fun i => w (i : Fin (n+1)).val) ∈ C}, next d (w n) B ∂L)
def utility (d : Data X Y A) (w : Path X Y A) :=
  (∑' n : ℕ, d.beta ^ n * d.cost (w n)) ^ 2
theorem utilityMeas (d : Data X Y A) : Measurable (utility d) := by
  have hm : Measurable (fun w : Path X Y A => ∑' n : ℕ, d.beta ^ n * d.cost (w n)) :=
    Measurable.ennreal_tsum (fun n => measurable_const.mul (d.mc.comp (measurable_pi_apply n)))
  unfold utility
  simp only [pow_two]
  exact hm.mul hm
structure Family (d : Data X Y A) (p : Rule d) where
  law : Y → Measure (Path X Y A)
  valid : ∀ y, follows d p y (law y)
  reg : Measurable law
def pathValue (d : Data X Y A) (p : Rule d) (L : Family d p) :=
  ∫⁻ w, utility d w ∂(d.prior.bind L.law)
def original (d : Data X Y A) (p : Rule d) (L : Family d p) :=
  ∫⁻ y, ∫⁻ w, utility d w ∂(L.law y) ∂d.prior
theorem mix (d : Data X Y A) (p : Rule d) (L : Family d p) :
    pathValue d p L = original d p L := by
  unfold pathValue original
  exact Measure.lintegral_bind L.reg (utilityMeas d)
theorem infPolicies (d : Data X Y A) :
    (⨅ p : Rule d, ⨅ L : Family d p, pathValue d p L) =
    (⨅ p : Rule d, ⨅ L : Family d p, original d p L) := by
  simp_rw [mix]
#print axioms utilityMeas
#print axioms mix
#print axioms infPolicies
end Audit541
end

noncomputable section
namespace Audit541
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
def accrued (d : Data X Y A) (w : Path X Y A) (n : ℕ) :=
  ∑ i in Finset.range n, d.beta ^ i * d.cost (w i)
theorem accumulated (d : Data X Y A) (w : Path X Y A) :
    accrued d w 0 = 0 ∧
    (∀ n, accrued d w (n+1) = accrued d w n + d.beta ^ n * d.cost (w n)) ∧
    utility d w = (⨆ n, accrued d w n)^2 := by
  refine ⟨by simp [accrued],fun n => Finset.sum_range_succ _ n,?_⟩
  simp only [utility,accrued,ENNReal.tsum_eq_iSup_nat]

def bounded (d : Data X Y A) (lo hi : ℝ≥0∞) :=
  0 < lo ∧ lo < hi ∧ hi < ⊤ ∧ ∀ x y a, d.allowed x a → d.cost (x,y,a) ∈ Icc lo hi
def limit (d : Data X Y A) (c : ℝ≥0∞) := (c / (1-d.beta))^2

theorem series (d : Data X Y A) (c : ℝ≥0∞) :
    (∑' n : ℕ, d.beta^n*c)^2 = limit d c := by
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,limit,div_eq_mul_inv,mul_comm]

theorem pathBounds (d : Data X Y A) (p : Rule d) (L : Family d p) (y : Y)
    (lo hi : ℝ≥0∞) (hb : bounded d lo hi) :
    ∀ᵐ w ∂L.law y, utility d w ∈ Icc (limit d lo) (limit d hi) := by
  have hp := ae_all_iff.mpr (L.valid y).2.2.1
  filter_upwards [hp] with w hw
  have h (n : ℕ) : d.cost (w n) ∈ Icc lo hi := by
    have ha : d.allowed (w n).1 (w n).2.2 := by
      rw [hw n]; exact p.valid n (hist w n)
    exact hb.2.2.2 _ _ _ ha
  rw [←series,←series]
  constructor
  · exact pow_le_pow_left' (ENNReal.tsum_le_tsum (fun n =>
      mul_le_mul_left' (h n).1 (d.beta ^ n))) _
  · exact pow_le_pow_left' (ENNReal.tsum_le_tsum (fun n =>
      mul_le_mul_left' (h n).2 (d.beta ^ n))) _

theorem expectedBounds (d : Data X Y A) (p : Rule d) (L : Family d p)
    (lo hi : ℝ≥0∞) (hb : bounded d lo hi) :
    pathValue d p L ∈ Icc (limit d lo) (limit d hi) := by
  have inner (y : Y) :
      (∫⁻ w, utility d w ∂L.law y) ∈ Icc (limit d lo) (limit d hi) := by
    letI := (L.valid y).1
    have h := pathBounds d p L y lo hi hb
    constructor
    · simpa using (lintegral_mono_ae (h.mono fun w hw => hw.1))
    · simpa using (lintegral_mono_ae (h.mono fun w hw => hw.2))
  letI := d.prob
  rw [mix,original]
  constructor
  · simpa using (lintegral_mono_ae (μ := d.prior) (eventually_of_forall fun y => (inner y).1))
  · simpa using (lintegral_mono_ae (μ := d.prior) (eventually_of_forall fun y => (inner y).2))
#print axioms accumulated
#print axioms series
#print axioms pathBounds
#print axioms expectedBounds
end Audit541
end
noncomputable section
namespace Audit541
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
abbrev Obs (X A : Type) (n : ℕ) := (Fin n → X) × (Fin n → A) × X
variable {n : ℕ}
def unpack (h : H X A n) : Obs X A n :=
  (fun i => (h.1 i).1, fun i => (h.1 i).2, h.2)
def pairUp (z : Obs X A n) : H X A n := (fun i => (z.1 i,z.2.1 i),z.2.2)
theorem observationIso :
    Measurable (@unpack X A n) ∧ Measurable (@pairUp X A n) ∧
    Function.LeftInverse (@unpack X A n) pairUp ∧ Function.LeftInverse (@pairUp X A n) unpack := by
  refine ⟨?_,?_,fun _ => rfl,fun _ => rfl⟩
  · exact (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).fst).prod_mk
      ((measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).snd).prod_mk
        measurable_snd)
  · exact (measurable_pi_lambda _ fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prod_mk
        ((measurable_pi_apply i).comp measurable_snd.fst)).prod_mk measurable_snd.snd

structure Physical (d : Data X Y A) where
  decide : (n : ℕ) → Obs X A n → A
  observable : ∀ n, Measurable (decide n)
  feasible : ∀ n z, d.allowed z.2.2 (decide n z)
variable {d : Data X Y A}
def submitted (p : Physical d) : Rule d where
  act n h := p.decide n (unpack h)
  obs n := (p.observable n).comp observationIso.1
  valid n h := p.feasible n (unpack h)
def execute (p : Rule d) : Physical d where
  decide n z := p.act n (pairUp z)
  observable n := (p.obs n).comp observationIso.2.1
  feasible n z := p.valid n (pairUp z)

-- All histories include those never reached under the chosen prior.
theorem allHistories (p : Rule d) (e : Physical d) :
    submitted (execute p) = p ∧ execute (submitted e) = e := ⟨rfl,rfl⟩

def validPath (p : Physical d) (y : Y) (L : Measure (Path X Y A)) :=
  IsProbabilityMeasure L ∧ (∀ᵐ w ∂L, (w 0).1 = d.first ∧ (w 0).2.1 = y) ∧
  (∀ n, ∀ᵐ w ∂L, (w n).2.2 = p.decide n
    ((fun i => (w i.val).1), (fun i => (w i.val).2.2), (w n).1)) ∧
  (∀ n : ℕ, ∀ C : Set (Fin (n+1) → X × Y × A), MeasurableSet C →
    ∀ B : Set (X × Y), MeasurableSet B →
    L {w | (fun i => w (i : Fin (n+1)).val) ∈ C ∧ ((w (n+1)).1,(w (n+1)).2.1) ∈ B} =
      ∫⁻ w in {w | (fun i => w (i : Fin (n+1)).val) ∈ C}, next d (w n) B ∂L)
theorem pathContract (p : Physical d) (y : Y) (L : Measure (Path X Y A)) :
    validPath p y L ↔ follows d (submitted p) y L := Iff.rfl

def total (d : Data X Y A) (w : Path X Y A) := ⨆ n, accrued d w n
theorem infiniteCost (d : Data X Y A) (w : Path X Y A) :
    Tendsto (fun n => accrued d w n) atTop (nhds (total d w)) ∧
    utility d w = total d w ^ 2 := by
  refine ⟨tendsto_atTop_iSup ?_,(accumulated d w).2.2⟩
  exact monotone_nat_of_le_succ fun n => by
    rw [(accumulated d w).2.1];exact le_add_right le_rfl

-- A single decision rule must serve every hidden initial condition, even
-- for priors with zero-mass initial states.
def physicalCosts (d : Data X Y A) (L : Y → Measure (Path X Y A)) :=
  {v | ∃ p : Physical d, Measurable L ∧ (∀ y, validPath p y (L y)) ∧
      (∫⁻ y, ∫⁻ w, total d w ^ 2 ∂L y ∂d.prior) = v}
theorem allPolicies (d : Data X Y A) (L : Y → Measure (Path X Y A)) :
    physicalCosts d L =
    {v | ∃ p : Rule d, ∃ f : Family d p, f.law = L ∧ pathValue d p f = v} := by
  ext v
  constructor
  · rintro ⟨p,hm,hl,rfl⟩
    let g : Family d (submitted p) := ⟨L,fun y => (pathContract _ _ _).mp (hl y),hm⟩
    refine ⟨submitted p,g,rfl,?_⟩
    rw [mix,original]
    simp only [fun w => (infiniteCost d w).2,g]
  · rintro ⟨p,f,rfl,rfl⟩
    refine ⟨execute p,f.reg,fun y => f.valid y,?_⟩
    rw [mix,original]
    simp only [fun w => (infiniteCost d w).2]

theorem attainable (d : Data X Y A) :
    {v | ∃ L, v ∈ physicalCosts d L} =
    {v | ∃ p : Rule d, ∃ f : Family d p, pathValue d p f = v} := by
  ext v
  constructor
  · rintro ⟨L,h⟩
    rw [allPolicies] at h
    obtain ⟨p,f,_,e⟩ := h;exact ⟨p,f,e⟩
  · rintro ⟨p,f,e⟩
    refine ⟨f.law,?_⟩
    rw [allPolicies];exact ⟨p,f,rfl,e⟩
#print axioms observationIso
#print axioms allHistories
#print axioms pathContract
#print axioms infiniteCost
#print axioms allPolicies
#print axioms attainable
end Audit541
end
noncomputable section
namespace Audit541
open MeasureTheory Set Filter
open scoped ENNReal
variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
-- Restart at any observed initial state, keeping the SAME decision functions,
-- including on zero-probability histories.
def start26 (d : Data X Y A) (x : X) := {d with first := x}
variable {d : Data X Y A}
def physicalAt26 (p : Physical d) (x : X) : Physical (start26 d x) :=
  ⟨p.decide,p.observable,p.feasible⟩
def ruleAt26 (p : Rule d) (x : X) : Rule (start26 d x) :=
  ⟨p.act,p.obs,p.valid⟩
def actual26 (p : Physical d) (x : X) (L : Y → Measure (Path X Y A)) (v : ℝ≥0∞) :=
  Measurable L ∧ (∀ y, validPath (physicalAt26 p x) y (L y)) ∧
  (∫⁻ y, ∫⁻ w, total (start26 d x) w ^ 2 ∂L y ∂d.prior) = v
def code26 (p : Rule d) (x : X) (L : Y → Measure (Path X Y A)) (v : ℝ≥0∞) :=
  ∃ f : Family (start26 d x) (ruleAt26 p x), f.law = L ∧
    pathValue (start26 d x) (ruleAt26 p x) f = v
theorem policy26 (p : Physical d) :
    actual26 p = code26 (submitted p) := by
  funext x L v
  apply propext
  constructor
  · rintro ⟨hm,h,rfl⟩
    let f : Family (start26 d x) (ruleAt26 (submitted p) x) := ⟨L,h,hm⟩
    refine ⟨f,rfl,?_⟩
    rw [mix,original]
    simp only [fun w => (infiniteCost (start26 d x) w).2] <;> rfl
  · rintro ⟨f,rfl,rfl⟩
    refine ⟨f.reg, f.valid, ?_⟩
    rw [mix,original]
    simp only [fun w => (infiniteCost (start26 d x) w).2] <;> rfl
theorem performance26 (d : Data X Y A) :
    range (@actual26 X Y A _ _ _ d) = range (@code26 X Y A _ _ _ d) := by
  ext g
  constructor
  · rintro ⟨p,rfl⟩; exact ⟨submitted p,(policy26 p).symm⟩
  · rintro ⟨q,rfl⟩; exact ⟨execute q,policy26 (execute q)⟩
theorem initialValues26 (d : Data X Y A) (x : X) :
    sInf {v | ∃ p : Physical d, ∃ L, actual26 p x L v} =
    sInf {v | ∃ q : Rule d, ∃ L, code26 q x L v} := by
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨p,L,h⟩;rw [policy26] at h;exact ⟨_,L,h⟩
  · rintro ⟨q,L,h⟩;exact ⟨execute q,L,by rw [policy26];exact h⟩
#print axioms policy26
#print axioms performance26
#print axioms initialValues26
end Audit541
end