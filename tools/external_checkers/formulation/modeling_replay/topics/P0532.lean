import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Set MeasureTheory
open scoped ENNReal Interval
noncomputable section
namespace DistortedTransport
abbrev I := Set.Icc (0 : ℝ) 1
abbrev Square := I × I
abbrev Plan := Measure Square
def zsum (q : Square) : ℝ := q.1.val + q.2.val
theorem zmeas : Measurable zsum :=
  (continuous_subtype_val.comp continuous_fst).measurable.add
    (continuous_subtype_val.comp continuous_snd).measurable
def feasible (u : Measure I) (p : Plan) : Prop :=
  IsProbabilityMeasure p ∧
  (∀ a : Set I, MeasurableSet a → p (Prod.fst ⁻¹' a) = u a) ∧
  (∀ a : Set I, MeasurableSet a → p (Prod.snd ⁻¹' a) = u a)
def coupled (u : Measure I) (p : Plan) : Prop :=
  IsProbabilityMeasure p ∧ ∀ a : Set I, MeasurableSet a →
    p (Prod.fst ⁻¹' a) = u a ∧ p (Prod.snd ⁻¹' a) = u a
theorem marginals (u : Measure I) (p : Plan) : feasible u p ↔ coupled u p := by
  constructor
  · rintro ⟨h,f,s⟩; exact ⟨h,fun a ha=>⟨f a ha,s a ha⟩⟩
  · rintro ⟨h,b⟩; exact ⟨h,fun a ha=>(b a ha).1,fun a ha=>(b a ha).2⟩
def low (t : ℝ) := 2*t-2*t^2
def high (t : ℝ) := 1-2*t+2*t^2
def distortion (t : ℝ) := if t ≤ 1/2 then low t else high t
def altDistortion (t : ℝ) := if t < 1/2 then low t else high t
theorem breakpoint : ∀ t, distortion t = altDistortion t := by
  intro t
  rcases lt_trichotomy t (1/2) with h|h|h
  · simp only [distortion,altDistortion,if_pos h,if_pos h.le]
  · subst t; norm_num [distortion,altDistortion,low,high]
  · simp only [distortion,altDistortion,if_neg (not_le.mpr h),if_neg (not_lt.mpr h.le)]
def tail (p : Plan) (z : ℝ) : ℝ := (p {q | z < zsum q}).toReal
def imageTail (p : Plan) (z : ℝ) : ℝ := ((Measure.map zsum p) (Set.Ioi z)).toReal
theorem tails (p : Plan) (z : ℝ) : imageTail p z = tail p z := by
  simp only [imageTail,tail,Measure.map_apply zmeas measurableSet_Ioi]; rfl
def zeroI : I := ⟨0,by norm_num⟩
theorem lowerSupport (p : Plan) [IsProbabilityMeasure p] (z : ℝ) (hz : z < 0) :
    tail p z = 1 := by
  have e : {q : Square | z < zsum q} = univ := by
    apply eq_univ_of_forall; intro q; exact lt_of_lt_of_le hz (add_nonneg q.1.2.1 q.2.2.1)
  simp [tail,e]
theorem upperSupport (p : Plan) (z : ℝ) (hz : 2 ≤ z) : tail p z = 0 := by
  have e : {q : Square | z < zsum q} = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr; intro q h
    have h1:=q.1.2.2; have h2:=q.2.2.2; change z < q.1.val + q.2.val at h; linarith
  simp [tail,e]
theorem atZero (u : Measure I) (p : Plan) (hf : feasible u p) (noAtom : u {zeroI} = 0) :
    tail p 0 = 1 := by
  letI := hf.1
  let E := {q : Square | 0 < zsum q}
  have hE : MeasurableSet E := zmeas measurableSet_Ioi
  have hsub : Eᶜ ⊆ Prod.fst ⁻¹' ({zeroI} : Set I) := by
    intro q h
    have h1 := q.1.2.1; have h2 := q.2.2.1
    change ¬ 0 < q.1.val + q.2.val at h
    change q.1 = zeroI
    apply Subtype.ext; change q.1.val=0; linarith
  have hn := measure_mono_null hsub ((hf.2.1 _ (measurableSet_singleton _)).trans noAtom)
  have hc:=measure_compl hE.compl (by rw [hn]; simp : p Eᶜ ≠ ⊤)
  have hmass : p E = 1 := by simpa [hn] using hc
  change (p E).toReal=1; simp [hmass]
def refCost (p : Plan) : ℝ := ∫ z in (0:ℝ)..2, distortion (tail p z)
def candidateCost (p : Plan) : ℝ := ∫ z in (0:ℝ)..2, altDistortion (imageTail p z)
theorem eachCost (p : Plan) : candidateCost p = refCost p := by
  simp only [candidateCost,refCost,tails,breakpoint]
theorem wholeGraph (u : Measure I) :
    {v : Plan × ℝ | feasible u v.1 ∧ v.2 = refCost v.1} =
    {v : Plan × ℝ | coupled u v.1 ∧ v.2 = candidateCost v.1} := by
  ext v; simp only [Set.mem_setOf_eq,marginals,eachCost]
#print axioms wholeGraph
#print axioms atZero
#print axioms lowerSupport
#print axioms upperSupport
end DistortedTransport


