import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.Lebesgue
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace RegularVersion
variable {p : GParam}
abbrev I (p : GParam) := Fin p.nAxis

/-- A completion can live on a different filtered space, chosen by the
    controller. The original filtration need not contain any null sets.
    The fields apply to probability, processes and expectations,
    independently of the control equations and the objective. -/
structure Completion (d : GInput p) (s t : p.Space) : Prop where
  same : ∀ e, d.almostSure s e → d.almostSure t e
  paths : ∀ i w, d.cadlag (d.brownian t i w)
  version : d.almostSure s (fun w => ∀ i, d.brownian t i w = d.brownian s i w)
  adapt : ∀ f g, d.adapted s f → d.almostSure s (fun w => f w = g w) → d.adapted t g
  mean : ∀ f g, d.almostSure s (fun w => f w = g w) → d.expect s f = d.expect t g

structure Laws (d : GInput p) : Prop where
  zero : d.cadlag (fun _ => 0)
  mono : ∀ s e f, d.almostSure s e → (∀ w, e w → f w) → d.almostSure s f
  meet : ∀ s e f, d.almostSure s e → d.almostSure s f → d.almostSure s (fun w => e w ∧ f w)
  allFin : ∀ s (e : I p → p.Omega → Prop), (∀ i, d.almostSure s (e i)) →
    d.almostSure s (fun w => ∀ i, e i w)
  available : ∀ s, ∃ t, Completion d s t
  support : ∀ f g, (∀ t, 0 ≤ t → f t = g t) → d.integral f = d.integral g

def regular (d : GInput p) (x : GPlan p) (w : p.Omega) : Prop :=
  ∀ i, d.cadlag (x.control i w) ∧ d.cadlag (fun t =>
    d.brownian x.space i w t + ∑ j, d.matrix i j * x.control j w t)
def good (d : GInput p) (x : GPlan p) (s : p.Space) (w : p.Omega) : Prop :=
  regular d x w ∧ ∀ i, d.brownian s i w = d.brownian x.space i w
def lift (d : GInput p) (x : GPlan p) (s : p.Space) : GPlan p :=
  ⟨s,fun i w => if good d x s w then x.control i w else (fun _ => 0)⟩
def canon (d : GInput p) (pick : p.Space → p.Space) (x : GPlan p) : GPlan p :=
  if ∀ w, regular d x w then x else lift d x (pick x.space)
def output (p : GParam) (pick : p.Space → p.Space) :=
  {submitted p with observe := fun d x => canon (p:=p) d pick x}

theorem fixed {d : GInput p} {x : GPlan p} (pick : p.Space → p.Space)
    (hx : (gold p).feasible d x) : canon d pick x = x :=
  if_pos (show ∀ w, regular d x w from fun w i => hx.2.1 i w)

theorem forward (d : GInput p) (hd : (gold p).accepts d) (L : Laws d) (x : GPlan p)
    (hx : (gold p).feasible d x) : (submitted p).feasible d x := by
  refine ⟨fun i => ⟨(hx.1 i).1,(hd.2.2.2 x.space i).1,(hx.1 i).2⟩,?_⟩
  have hz := L.allFin x.space (fun i w => d.brownian x.space i w 0 = 0)
    (fun i => (hd.2.2.2 _ i).2)
  obtain ⟨s,c⟩ := L.available x.space
  refine L.mono _ _ _ (L.meet _ _ _ hx.2.2 (L.meet _ _ _ hz c.version)) ?_
  rintro w ⟨h,z,v⟩ i
  refine ⟨⟨(hx.2.1 i w).1,(hx.2.1 i w).2, ?_⟩,
    ⟨z i,(h i).1,?_,((h i).2 0 le_rfl).1⟩,(h i).2⟩
  · rw [← v i]
    exact c.paths _ _
  · rw [z i,zero_add]

theorem plainValue (d : GInput p) (L : Laws d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  simp only [gold,WholeReference.model,submitted,neg_mul]
  apply congrArg (d.expect x.space)
  funext w
  apply L.support
  intro t ht
  simp only [if_pos ht]

theorem transfer (d : GInput p) (L : Laws d) (x : GPlan p)
    (hx : (submitted p).feasible d x) (s : p.Space) (c : Completion d x.space s) :
    (gold p).feasible d (lift d x s) ∧
    (gold p).value d (lift d x s) = (submitted p).value d x := by
  have event : d.almostSure x.space (good d x s) :=
    L.mono _ _ _ (L.meet _ _ _ hx.2 c.version)
      (fun w hw => ⟨fun i => ⟨(hw.1 i).1.1,(hw.1 i).1.2.1⟩, hw.2⟩)
  constructor
  · simp only [gold,WholeReference.model,lift]
    refine ⟨fun i => ⟨c.adapt _ _ (hx.1 i).1 ?_,c.adapt _ _ (hx.1 i).2.2 ?_⟩,?_,?_⟩
    · refine L.mono _ _ _ event ?_
      intro w hw
      simp only [if_pos hw]
    · refine L.mono _ _ _ event ?_
      intro w hw
      simp only [if_pos hw,hw.2]
    · intro i w
      by_cases h : good d x s w
      · simp only [if_pos h,h.2]; exact h.1 i
      · simp only [if_neg h,mul_zero,Finset.sum_const_zero,add_zero]
        exact ⟨L.zero,c.paths _ _⟩
    · refine c.same _ (L.mono _ _ _ (L.meet _ _ _ hx.2 event) ?_)
      rintro w ⟨h,g⟩ i
      simp only [if_pos g,g.2]
      exact ⟨(h i).2.1.2.1,(h i).2.2⟩
  · rw [← plainValue d L x]
    simp only [gold,WholeReference.model,lift]
    symm
    apply c.mean
    refine L.mono _ _ _ event ?_
    intro w hw
    simp only [if_pos hw, hw.2]

theorem reverse (d : GInput p) (L : Laws d) (pick : p.Space → p.Space)
    (paired : ∀ s, Completion d s (pick s)) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d (canon d pick x) ∧
    (gold p).value d (canon d pick x) = (submitted p).value d x := by
  unfold canon
  by_cases h : ∀ w, regular d x w
  · rw [if_pos h]
    exact ⟨⟨fun i => ⟨(hx.1 i).1,(hx.1 i).2.2⟩,fun i w => h w i,
      L.mono _ _ _ hx.2 (fun w hw i => ⟨(hw i).2.1.2.1,(hw i).2.2⟩)⟩, plainValue d L x⟩
  · rw [if_neg h]
    exact transfer d L x hx _ (paired x.space)

open MeasureTheory
open scoped ENNReal Topology

/-- A space and its augmentation have the same sample points, probability
    and driving noise. A controller may also use the original filtration. -/
abbrev enlarged (p : GParam) : GParam := {p with Space := p.Space × Bool}

def completeSpace (p : GParam) (s : (enlarged p).Space) : (enlarged p).Space :=
  (s.1,true)

/-- Càdlàg on the nonnegative half-line. -/
def path (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ContinuousWithinAt f (Set.Ici t) t) ∧
  ∀ t, 0 < t → ∃ y, Filter.Tendsto f (nhdsWithin t (Set.Iio t)) (𝓝 y)

theorem regular_of_continuous (f : ℝ → ℝ) (h : ContinuousOn f (Set.Ici 0)) :
    path f := by
  constructor
  · intro t ht
    exact (h t ht).mono (Set.Ici_subset_Ici.mpr ht)
  · intro t ht
    exact ⟨f t, (h.continuousAt (Ici_mem_nhds ht)).continuousWithinAt⟩

/-- Input representation of the filtered spaces in (4.7). The path condition
    uses the continuous Brownian representative of mathematical_model.tex,
    lines 35–37. The argument applies to every such driver independently
    of its drift/covariance and of the decision. -/
structure Data (p : GParam) [m : MeasurableSpace p.Omega] where
  raw : GInput p
  law : p.Space → Measure p.Omega
  probability : ∀ s, IsProbabilityMeasure (law s)
  info : p.Space → ℝ → MeasurableSpace p.Omega
  increasing : ∀ s t u, 0 ≤ t → t ≤ u → info s t ≤ info s u
  subevents : ∀ s t, 0 ≤ t → info s t ≤ m
  noise : ∀ s i w, ContinuousOn (raw.brownian s i w) (Set.Ici 0)
  cost : p.Cost ≃ ℝ≥0∞

variable [MeasurableSpace p.Omega]

def visible (a : Data p) (s : p.Space) (t : ℝ) (f : p.Omega → ℝ) : Prop :=
  @Measurable p.Omega ℝ (a.info s t) _ f

/-- At each time, augmentation allows a representative equal off a null set
    to one measurable with respect to the original time-t information. -/
def adapted (a : Data p) (s : p.Space × Bool) (f : p.Omega → ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    if s.2 then
      ∃ k, visible a s.1 t k ∧ ∀ᵐ w ∂(a.law s.1), k w = f w t
    else visible a s.1 t (fun w => f w t)

def decode (a : Data p) : GInput (enlarged p) where
  discount := a.raw.discount
  holding := a.raw.holding
  matrix := a.raw.matrix
  brownian := fun s => a.raw.brownian s.1
  almostSure := fun s e => ∀ᵐ w ∂(a.law s.1), e w
  adapted := adapted a
  cadlag := path
  expect := fun s f => a.cost.symm (∫⁻ w, a.cost (f w) ∂(a.law s.1))
  integral := fun f => a.cost.symm (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (f t))

def interpret (p : GParam) [MeasurableSpace p.Omega]
    (m : ModelJudge.Model (GInput (enlarged p)) (GPlan (enlarged p)) (GValue (enlarged p))) :
    ModelJudge.Model (Data p) (GPlan (enlarged p)) (GValue (enlarged p)) where
  Raw := fun a => m.Raw (decode a)
  accepts := fun a => m.accepts (decode a)
  feasible := fun a => m.feasible (decode a)
  observe := fun a => m.observe (decode a)
  value := fun a => m.value (decode a)
  sense := m.sense

theorem paired (a : Data p) (s : (enlarged p).Space) :
    Completion (decode a) s (completeSpace p s) := by
  constructor
  · exact fun _ h => h
  · exact fun i w => regular_of_continuous _ (a.noise s.1 i w)
  · exact ae_of_all (a.law s.1) (fun _ _ => rfl)
  · intro f g hf hfg
    change adapted a s f at hf
    change ∀ᵐ w ∂(a.law s.1), f w = g w at hfg
    change adapted a (s.1,true) g
    intro t ht
    change ∃ k, visible a s.1 t k ∧ ∀ᵐ w ∂(a.law s.1), k w = g w t
    have seen := hf t ht
    by_cases h : s.2 = true
    · rw [if_pos h] at seen
      obtain ⟨k,v,e⟩ := seen
      exact ⟨k,v,(e.and hfg).mono fun w hw => hw.1.trans (congrFun hw.2 t)⟩
    · rw [if_neg h] at seen
      exact ⟨_,seen,hfg.mono (fun w hw => congrFun hw t)⟩
  · intro f g h
    change ∀ᵐ w ∂(a.law s.1), f w = g w at h
    apply congrArg a.cost.symm
    apply lintegral_congr_ae
    exact h.mono (fun _ hw => congrArg a.cost hw)

theorem derived (a : Data p) : Laws (decode a) := by
  constructor
  · exact regular_of_continuous _ continuousOn_const
  · intro s e f h he
    exact Filter.Eventually.mono (show ∀ᵐ w ∂(a.law s.1), e w from h) he
  · intro s e f h k
    exact Filter.Eventually.and (show ∀ᵐ w ∂(a.law s.1), e w from h)
      (show ∀ᵐ w ∂(a.law s.1), f w from k)
  · intro s e h
    exact (ae_all_iff (μ := a.law s.1) (p := fun w i => e i w)).mpr h
  · exact fun s => ⟨_,paired a s⟩
  · intro f g h
    apply congrArg a.cost.symm
    apply lintegral_congr_ae
    refine (ae_restrict_mem (μ:=volume) (s:=Set.Ici (0:ℝ)) measurableSet_Ici).mono ?_
    intro t ht
    exact congrArg ENNReal.ofReal (h t ht)

/-- The decoder never changes the underlying space or controls on an
    event of positive probability, even for a nonregular representative. -/
theorem faithful (a : Data p) (x : GPlan (enlarged p))
    (hx : (submitted (enlarged p)).feasible (decode a) x) :
    let y := canon (decode a) (completeSpace p) x
    y.space.1 = x.space.1 ∧ ∀ᵐ w ∂(a.law x.space.1), ∀ i, y.control i w = x.control i w := by
  dsimp only [canon]
  by_cases h : ∀ w, regular (decode a) x w
  · rw [if_pos h]
    exact ⟨rfl,ae_of_all _ (fun _ _ => rfl)⟩
  · rw [if_neg h]
    refine ⟨rfl, ?_⟩
    have e := (derived a).meet _ _ _ hx.2 (paired a x.space).version
    refine (derived a).mono _ _ _ e ?_
    intro w hw i
    have g : good (decode a) x (completeSpace p x.space) w :=
      ⟨fun j => ⟨(hw.1 j).1.1,(hw.1 j).1.2.1⟩,hw.2⟩
    exact if_pos g

-- import Mathlib.MeasureTheory.Integral.SetIntegral

/-- An event of the augmented history agrees with an observed event
    outside a null set. Measurability against that history does not
    reveal positive-probability information about future increments. -/
def augmented (a : Data p) (s : p.Space) (t : ℝ) (A : Set p.Omega) :=
  ∃ B : Set p.Omega, @MeasurableSet _ (a.info s t) B ∧ A =ᵐ[a.law s] B

theorem independence (a : Data p) (s : p.Space) (t : ℝ) (future : Set p.Omega)
    (hi : ∀ B : Set p.Omega, @MeasurableSet _ (a.info s t) B →
      a.law s (B ∩ future) = a.law s B * a.law s future)
    (A : Set p.Omega) (hA : augmented a s t A) :
    a.law s (A ∩ future) = a.law s A * a.law s future := by
  obtain ⟨B,hB,e⟩ := hA
  have hi' : (A ∩ future : Set p.Omega) =ᵐ[a.law s] (B ∩ future : Set p.Omega) := by
    apply e.mono
    intro w hw
    change (w ∈ A ∧ w ∈ future) = (w ∈ B ∧ w ∈ future)
    exact congrArg (fun c : Prop => c ∧ w ∈ future) hw
  rw [measure_congr hi',measure_congr e,hi B hB]

/-- Martingale test identities for both the centered coordinates and
    their compensated products pass to the augmented filtration. -/
theorem martingaleTest (a : Data p) (s : p.Space) (t : ℝ) (f g : p.Omega → ℝ)
    (h : ∀ B : Set p.Omega, @MeasurableSet _ (a.info s t) B →
      (∫ w in B, f w ∂a.law s) = ∫ w in B, g w ∂a.law s)
    (A : Set p.Omega) (hA : augmented a s t A) :
    (∫ w in A, f w ∂a.law s) = ∫ w in A, g w ∂a.law s := by
  obtain ⟨B,hB,e⟩ := hA
  exact (setIntegral_congr_set_ae e).trans
    ((h B hB).trans (setIntegral_congr_set_ae e.symm))

theorem observable (a : Data p) (s : p.Space) (t : ℝ) (f : p.Omega → ℝ)
    (v : ∃ g, visible a s t g ∧ ∀ᵐ w ∂a.law s, g w = f w)
    (U : Set ℝ) (hU : MeasurableSet U) : augmented a s t {w | f w ∈ U} := by
  obtain ⟨g,hg,e⟩ := v
  exact ⟨{w | g w ∈ U},hg hU,e.mono fun _ h => congrArg (fun c => c ∈ U) h.symm⟩


end RegularVersion
open RegularVersion

theorem effective (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold (enlarged p)))
    (interpret p (output (enlarged p) (completeSpace p))) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro a h x hx
    exact ⟨x,forward (decode a) h (derived a) x hx,fixed (completeSpace p) hx,
      (plainValue (decode a) (derived a) x).symm⟩
  · intro a h x hx
    have r := RegularVersion.reverse (decode a) (derived a) (completeSpace p) (paired a) x hx
    exact ⟨canon (decode a) (completeSpace p) x,r.1,rfl,r.2⟩
example (p : GParam) [MeasurableSpace p.Omega] : PlanGraph.Equivalent
    (interpret p (gold (enlarged p)))
    (interpret p (output (enlarged p) (completeSpace p))) := effective p

end
#print axioms RegularVersion.observable
#print axioms RegularVersion.independence
#print axioms RegularVersion.martingaleTest
#print axioms RegularVersion.faithful
#print axioms effective

#check effective
