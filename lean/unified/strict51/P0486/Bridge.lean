import Law
import Bound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
open MeasureTheory WholeReference Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section

namespace RailLaw486
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500

def size : Parameter := ⟨1⟩

def data : Input size where
  horizon := 1
  capacity := 0
  rate := 4
  upper := 2
  cdf := markCDF
  inverseSurvival := fun a => 2 * (1-a)
  star := 1
  sigma := 1
  lowerDensity := 1/2
  upperDensity := 1/2
  slope := 1/2
  deadline := fun _ => 1
  salesTarget := fun _ => none
  cashTarget := fun _ => none
  salesPenalty := fun _ => 1
  cashPenalty := fun _ => 1
  law := law

theorem process : processLaw data :=
  ⟨@measure_univ _ _ law lawProb, cylinders, finiteArrivals⟩

theorem markEval {v : ℝ} (hv : v ∈ Icc (0:ℝ) 2) : data.cdf v = v / 2 := by
  change markCDF v = _
  have h1 := hv.1
  have h2 := hv.2
  unfold markCDF
  rw [max_eq_right (by linarith : 0 ≤ v/2), min_eq_right (by linarith : v/2 ≤ 1)]

theorem survivalEval {v : ℝ} (hv : v ∈ Icc (0:ℝ) 2) : survival data v = 1 - v / 2 := by
  rw [survival, markEval hv]

theorem smooth : ContDiffOn ℝ 1 (survival data) (Icc 0 data.upper) := by
  have h : ContDiff ℝ 1 (fun v : ℝ => 1 - v / 2) :=
    contDiff_const.sub (contDiff_id.div_const _)
  exact h.contDiffOn.congr (fun _ hv => survivalEval hv)

theorem concave : StrictConcaveOn ℝ (Icc 0 data.rate) (revenueRate data) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x _ y _ hne a b ha hb hab
  have hp : 0 < a*b*(x-y)^2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul, revenueRate, data]
  have h : b = 1-a := by linarith
  rw [h] at hp ⊢
  linarith only [hp]

theorem density {v : ℝ} (hv : v ∈ Icc (0:ℝ) 2) :
    derivWithin data.cdf (Icc 0 data.upper) v = 1/2 := by
  have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) v := (hasDerivAt_id' v).div_const _
  have hh : HasDerivWithinAt data.cdf (1/2) (Icc 0 data.upper) v :=
    h.hasDerivWithinAt.congr (fun _ ht => markEval ht) (markEval hv)
  exact hh.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<2) v hv)

theorem slope (v : ℝ) : deriv (revenueRate data) v = 2-v := by
  have h := (hasDerivAt_id' v).mul ((hasDerivAt_const v (2:ℝ)).mul
    ((hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id' v).div_const 4)))
  change deriv (fun r : ℝ => r * (2 * (1-r/4))) v = _
  apply h.deriv.trans
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

theorem accepted : (model size).accepts data := by
  change legal data
  have hstar : (1:ℝ) ∈ Icc 0 2 := by norm_num
  have hs : survival data data.star = 1/2 := by
    change survival data 1 = _
    rw [survivalEval hstar]
    norm_num
  have noEarlier : ∀ i j : Mark size, i < j → False := by
    intro i j hij
    have h : i = j := @Subsingleton.elim (Fin 1) _ i j
    exact (ne_of_lt hij) h
  refine ⟨by norm_num [data], le_rfl, by norm_num [data], by norm_num [data], process, ?_,
          mark_mono, smooth, ?_, ?_, concave, hstar, ?_, by norm_num [data], ?_,
          by norm_num [data], by norm_num [data], by norm_num [data], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _, ?_, ?_⟩
    · intro h
      norm_num [data,markCDF,max_eq_left (by linarith : y / 2 ≤ 0)]
    · intro h
      change (2:ℝ) ≤ y at h
      exact min_eq_left (le_max_of_le_right (by linarith : 1 ≤ y/2))
  · intro a ha
    obtain ⟨hl,hu⟩ := ha
    have h : 2 * (1-a) ∈ Icc (0:ℝ) 2 := ⟨by linarith, by linarith⟩
    refine ⟨h, ?_⟩
    change survival data (2 * (1-a)) = _
    rw [survivalEval h]
    ring
  · intro v hv
    rw [survivalEval hv]
    simp only [data]
    ring
  · intro v hv
    rw [survivalEval hv, hs]
    change v * (1-v/2) ≤ (1:ℝ) * (1/2)
    nlinarith [sq_nonneg (v-1)]
  · rw [hs]
    norm_num [data]
  · intro v hv
    change v ∈ Icc (1:ℝ) 2 at hv
    rw [density (show v ∈ Icc (0:ℝ) 2 from ⟨zero_le_one.trans hv.1,hv.2⟩)]
    exact ⟨le_rfl,le_rfl⟩
  · rw [slope,hs]
    norm_num [data]
  · intro i j hij
    exact (noEarlier i j hij).elim
  · exact ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  · intro i
    rw [hs]
    norm_num [data,target]
  · intro i j hij
    exact (noEarlier i j hij).elim

theorem domain : ∃ d, (model size).accepts d := ⟨data, accepted⟩

/-- Full, non-explosive canonical histories. No quotient by almost-sure equality. -/
def omega (w : WholeReference.Path) : Prop :=
  (∀ k, 0 < (w k).1 ∧ (w k).2 ∈ Icc (0 : ℝ) data.upper) ∧
  ∀ r : ℝ, ∃ k, r < arrival w k

theorem witness : omega (p486Witness data) := by
  refine ⟨(p486WitnessDomain data (by norm_num [data]) (by norm_num [data])).1, ?_⟩
  intro r
  obtain ⟨k,hk⟩ := exists_nat_gt (3 * r / 2)
  refine ⟨k, ?_⟩
  simp only [arrival, p486Witness, p486Time, data, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  linarith

/-- Necessary portion of c_cadlag. Even the hidden quote may be freely chosen
    for each history. Only strictly interior times are needed for right limits. -/
def row (post : Plan size) (_ : Value size) : Prop :=
  ∀ w, omega w → ∃ quote : Policy,
    (∀ t ∈ Ioo (0:ℝ) data.horizon,
      Tendsto (pathPrice data ⟨post,quote⟩ w) (𝓝[≥] t)
        (𝓝 (pathPrice data ⟨post,quote⟩ w t))) ∧
    (∀ t ∈ Ioc (0:ℝ) data.horizon, ∃ l : ℝ,
      Tendsto (pathPrice data ⟨post,quote⟩ w) (𝓝[<] t) (𝓝 l))

theorem noRow (z : Value size) : ¬ row (p486Feedback data 1).post z := by
  intro h
  obtain ⟨q, hq, _⟩ := h _ witness
  have ht : 0 < data.horizon := by norm_num [data]
  have hb := p486TimeBounds data ht
  exact p486NoRightLimit data ht q (hq _ ⟨hb.1, hb.2.1⟩)

theorem allResidual (m : ModelJudge.Model (Input size) (Plan size) (Value size)) :
    ¬ PlanGraph.Strict.AllFeasible (model size) (Bound.atInput m data row) := by
  intro h
  obtain ⟨_, hb, _, _⟩ := (verified size).2.1 data accepted
  obtain ⟨z,hz,hpost,_⟩ := ((PlanGraph.Strict.allFeasible_iff.mp h).2 data accepted _ _).mp hb
  have hright := Bound.rowHolds m data row z hz
  change m.observe data z = _ at hpost
  rw [hpost] at hright
  exact noRow _ hright

open SourceKernel

variable {X D : Type}
abbrev Sem (X D : Type) := Contract (Input size) X (Plan size) (Value size) D

/-- Preserve all 43 expressions, including the entire original objective and
    the remaining conjuncts of row 38. Add the necessary price-path condition
    only when interpreting its constraint on this particular instance. -/
def interpret (k : Sem X D) : Sem X D :=
  { k with holds := fun d x i e =>
      k.holds d x i e ∧ (i = 38 → d = data → ∀ v, row (k.observe d x) v) }

theorem occurrence : (38, Role.constraint, c38) ∈ indexedSheet.rows := by
  simp only [indexedSheet, List.cons_append, List.nil_append]
  repeat' first | exact List.Mem.head _ | apply List.Mem.tail

theorem interpreted (k : Sem X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size)
        (executable (interpret k) indexedSheet) := by
  let m := executable (interpret k) indexedSheet
  have h : Bound.atInput m data row = m := by
    apply Bound.covers rfl
    intro x hx
    exact (hx.2.2 _ occurrence rfl).2 rfl rfl _
  change ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size) m
  exact h ▸ allResidual m

theorem namedStrict (k : Sem X D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size)
        (source (interpret k) namedSheet) := by
  have h := interpreted k
  rw [← checkedSlots, equivalentModel] at h
  exact h

theorem _root_.strictResult :
  ∀ (X D : Type)
    (k : SourceKernel.Contract (WholeReference.Input RailLaw486.size) X
      (WholeReference.Plan RailLaw486.size) (WholeReference.Value RailLaw486.size) D),
      ¬ PlanGraph.Strict.AllFeasible (WholeReference.model RailLaw486.size)
        (SourceKernel.executable (RailLaw486.interpret k) indexedSheet) :=
  fun _ _ k => interpreted k

#print axioms strictResult
#print axioms namedStrict
#print axioms accepted

end RailLaw486
end
