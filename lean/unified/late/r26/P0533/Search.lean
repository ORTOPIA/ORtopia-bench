
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
noncomputable section
namespace Audit533
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators
abbrev X (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def dot (a b : X n) := ∑ i, a i * b i
def variance (a : X n) (v : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j, a i * v i j * a j
structure Data (n : ℕ) where
  w : X n
  avg : X n
  cov : Fin n → Fin n → ℝ
  ground : X n → ℝ
  alpha : ℝ
  radius : ℝ
  nominal : Measure (X n)
def admissibleData (d : Data n) :=
  0 < n ∧ 0 < d.alpha ∧ d.alpha < 1 ∧ 0 < d.radius ∧
  (∀ i, 0 ≤ d.w i) ∧ ∑ i, d.w i = 1 ∧
  (∀ i j, d.cov i j = d.cov j i) ∧ (∀ a : X n, a ≠ 0 → 0 < variance a d.cov) ∧
  (∀ a, 0 ≤ d.ground a) ∧ (∀ a, d.ground a = 0 ↔ a = 0) ∧
  (∀ r : ℝ, ∀ a, d.ground (r • a) = |r| * d.ground a) ∧
  (∀ a b, d.ground (a+b) ≤ d.ground a + d.ground b) ∧
  IsProbabilityMeasure d.nominal ∧ Integrable d.ground d.nominal ∧
  (∀ a : X n, d.nominal.map (dot a) =
    gaussianReal (dot a d.avg) (Real.toNNReal (variance a d.cov)))
def loss (d : Data n) (x : X n) := -dot d.w x
def cost (d : Data n) (g : Measure (X n × X n)) :=
  ∫⁻ z, ENNReal.ofReal (d.ground (z.1 - z.2)) ∂g
def marginals (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :=
  IsProbabilityMeasure g ∧ ∀ S : Set (X n), MeasurableSet S →
    g (Prod.fst ⁻¹' S) = m S ∧ g (Prod.snd ⁻¹' S) = d.nominal S
def projections (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :=
  IsProbabilityMeasure g ∧ g.map Prod.fst = m ∧ g.map Prod.snd = d.nominal
theorem allCouplings (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :
    marginals d m g ↔ projections d m g := by
  constructor
  · rintro ⟨hg,h⟩
    refine ⟨hg,?_,?_⟩
    · ext S hs
      exact (Measure.map_apply measurable_fst hs).trans (h S hs).1
    · ext S hs
      exact (Measure.map_apply measurable_snd hs).trans (h S hs).2
  · rintro ⟨hg,e,f⟩
    refine ⟨hg,fun S hs => ?_⟩
    rw [← Measure.map_apply measurable_fst hs,← Measure.map_apply measurable_snd hs,e,f]
    exact ⟨rfl,rfl⟩
def ball (d : Data n) (m : Measure (X n)) (C : Measure (X n × X n) → Prop) :=
  IsProbabilityMeasure m ∧ Integrable d.ground m ∧
  ∃ z, IsLeast (cost d '' {g | C g}) z ∧ z ≤ ENNReal.ofReal d.radius
def raw (d : Data n) (m : Measure (X n)) :=
  sInf {t : ℝ | ENNReal.ofReal (1-d.alpha) < (m.map (loss d)) (Iio t)}
def target (d : Data n) (m : Measure (X n)) :=
  sInf {t : ℝ | ENNReal.ofReal (1-d.alpha) < m {x | loss d x < t}}
theorem risk (d : Data n) (m : Measure (X n)) : raw d m = target d m := by
  have hm : Measurable (loss d) := by
    unfold loss dot
    exact (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))).neg.measurable
  unfold raw target
  congr 1
  ext t
  simp only [mem_setOf_eq, Measure.map_apply hm measurableSet_Iio]
  rfl
theorem audit (d : Data n) :
    {v | ∃ m, ball d m (marginals d m) ∧ v = raw d m} =
    {v | ∃ m, ball d m (projections d m) ∧ v = target d m} := by
  have e (m : Measure (X n)) : marginals d m = projections d m :=
    funext fun g => propext (allCouplings d m g)
  simp_rw [e,risk]
#print axioms allCouplings
#print axioms risk
#print axioms audit
end Audit533
end

noncomputable section
namespace Audit533
open MeasureTheory Set Filter
open scoped ENNReal
variable {n : ℕ}

-- No choice of Euclidean norm. Obtain continuity from the four norm laws.
def unitVec (i : Fin n) : X n := fun j => if i = j then 1 else 0
def bound (d : Data n) (x : X n) :=
  ∑ i, |x i| * d.ground (unitVec i)
theorem domination (d : Data n) (hd : admissibleData d) (x : X n) :
    d.ground x ≤ bound d x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hz,hs,ht,_⟩ := hd
  have h (s : Finset (Fin n)) :
      d.ground (∑ i in s, x i • unitVec i) ≤ ∑ i in s, |x i| * d.ground (unitVec i) := by
    induction s using Finset.induction_on with
    | empty => simp [(hz 0).mpr rfl]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha]
      exact (ht _ _).trans (add_le_add (hs _ _).le ih)
  have e : ∑ i, x i • unitVec i = x := by
    ext j
    simp [Finset.sum_apply,unitVec,mul_ite]
  simpa only [e,bound] using h Finset.univ

theorem normContinuous (d : Data n) (hd : admissibleData d) : Continuous d.ground := by
  have h := domination d hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ht,_⟩ := hd
  have hc : Continuous (bound d) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).abs.mul continuous_const
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have lo : Tendsto (fun y => d.ground x - bound d (x-y)) (nhds x) (nhds (d.ground x)) := by
    have hg := (continuous_const.sub (hc.comp (continuous_const.sub continuous_id)) :
      Continuous (fun y => d.ground x - bound d (x-y))).continuousAt (x := x)
    simpa [ContinuousAt,bound] using hg
  have hi : Tendsto (fun y => bound d (y-x) + d.ground x) (nhds x) (nhds (d.ground x)) := by
    have hg := ((hc.comp (continuous_id.sub continuous_const)).add continuous_const :
      Continuous (fun y => bound d (y-x) + d.ground x)).continuousAt (x := x)
    simpa [ContinuousAt,bound] using hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro y
    have hh := ht (x-y) y
    rw [sub_add_cancel] at hh
    change d.ground x - bound d (x-y) ≤ d.ground y
    linarith [h (x-y)]
  · intro y
    have hh := ht (y-x) x
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add (h (y-x)) le_rfl)

theorem shiftOrigin (d : Data n) (hd : admissibleData d) (m : Measure (X n))
    [IsProbabilityMeasure m] :
    (∃ a, Integrable (fun x => d.ground (x-a)) m) ↔ Integrable d.ground m := by
  constructor
  · rintro ⟨a,ha⟩
    refine (ha.add (integrable_const (d.ground a))).mono'
      (normContinuous d hd).aestronglyMeasurable ?_
    obtain ⟨_,_,_,_,_,_,_,_,hn,_,_,ht,_⟩ := hd
    refine eventually_of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
    simpa only [sub_add_cancel,Pi.add_apply] using ht (x-a) a
  · intro h; exact ⟨0,by simpa⟩

def reference (d : Data n) (m : Measure (X n)) :=
  IsProbabilityMeasure m ∧ (∃ a, Integrable (fun x => d.ground (x-a)) m) ∧
  ∃ z, IsLeast (cost d '' {g | marginals d m g}) z ∧ z ≤ ENNReal.ofReal d.radius

theorem everyLaw (d : Data n) (hd : admissibleData d) (m : Measure (X n)) :
    (reference d m ↔ ball d m (projections d m)) ∧ target d m = raw d m := by
  refine ⟨?_,(risk d m).symm⟩
  by_cases h : IsProbabilityMeasure m
  · have e : marginals d m = projections d m := funext fun g => propext (allCouplings d m g)
    unfold reference ball
    rw [shiftOrigin d hd m,e]
  · simp [reference,ball,h]

theorem worstRisk (d : Data n) (hd : admissibleData d) :
    sSup (target d '' {m | reference d m}) =
    sSup (raw d '' {m | ball d m (projections d m)}) := by
  have hf : target d = raw d := funext fun m => (everyLaw d hd m).2
  simp_rw [hf,fun m => (everyLaw d hd m).1]
#print axioms domination
#print axioms normContinuous
#print axioms shiftOrigin
#print axioms everyLaw
#print axioms worstRisk
end Audit533
end
namespace Audit533
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
variable {n : ℕ}

-- No finite-moment premise on the candidate law: derive it from an actual
-- joint transport of finite cost and the given nominal first moment.
theorem finiteFromTransport (d : Data n) (hd : admissibleData d) (m : Measure (X n))
    (g : Measure (X n × X n)) (hg : projections d m g) (hc : cost d g < ⊤) :
    Integrable d.ground m := by
  have cont := normContinuous d hd
  obtain ⟨_,_,_,_,_,_,_,_,hn,_,_,tri,_,hnu,_⟩ := hd
  have hi : Integrable (fun z : X n × X n => d.ground (z.1-z.2)) g := by
    refine ⟨(cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable,?_⟩
    have nn : 0 ≤ᵐ[g] (fun z : X n × X n => d.ground (z.1-z.2)) :=
      eventually_of_forall fun z => hn _
    exact (hasFiniteIntegral_iff_ofReal nn).mpr hc
  have hs : Integrable (d.ground ∘ Prod.snd) g := by
    apply (integrable_map_measure cont.aestronglyMeasurable measurable_snd.aemeasurable).mp
    rw [hg.2.2]
    exact hnu
  rw [← hg.2.1]
  apply (integrable_map_measure cont.aestronglyMeasurable measurable_fst.aemeasurable).mpr
  refine (hi.add hs).mono' (cont.comp continuous_fst).aestronglyMeasurable ?_
  refine eventually_of_forall fun z => ?_
  change ‖d.ground z.1‖ ≤ d.ground (z.1-z.2) + d.ground z.2
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  simpa only [sub_add_cancel] using tri (z.1-z.2) z.2

-- The displayed ball in the opening problem quantifies over every Borel
-- probability; test attainment of min in Eq. (1) by an explicit transport.
def transportWitness (d : Data n) (m : Measure (X n)) (g : Measure (X n × X n)) :=
  marginals d m g ∧ cost d g ≤ ENNReal.ofReal d.radius ∧
  ∀ h, marginals d m h → cost d g ≤ cost d h

theorem budgetGraph (d : Data n) (hd : admissibleData d) (m : Measure (X n)) :
    (IsProbabilityMeasure m ∧ ∃ g, transportWitness d m g) ↔
      ball d m (projections d m) := by
  constructor
  · rintro ⟨hm,g,hg,hc,hmin⟩
    have h := (allCouplings d m g).mp hg
    refine ⟨hm,finiteFromTransport d hd m g h (lt_of_le_of_lt hc ENNReal.ofReal_lt_top),
       cost d g,⟨⟨g,h,rfl⟩,?_⟩,hc⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hmin z ((allCouplings d m z).mpr hz)
  · rintro ⟨hm,_,_,⟨⟨g,hg,rfl⟩,hmin⟩,hc⟩
    refine ⟨hm,g,(allCouplings d m g).mpr hg,hc,fun z hz => ?_⟩
    exact hmin ⟨z,(allCouplings d m z).mp hz,rfl⟩

theorem portfolioGraph (d : Data n) (hd : admissibleData d) :
    {p : Measure (X n) × ℝ | (IsProbabilityMeasure p.1 ∧ ∃ g, transportWitness d p.1 g) ∧
      p.2 = target d p.1} =
    {p : Measure (X n) × ℝ | ball d p.1 (projections d p.1) ∧ p.2 = raw d p.1} := by
  ext p
  exact and_congr (budgetGraph d hd p.1) (by rw [risk])
#print axioms finiteFromTransport
#print axioms budgetGraph
#print axioms portfolioGraph
end
end Audit533
