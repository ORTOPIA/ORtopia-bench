import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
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
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Analysis.Calculus.Deriv.Inv
-- import Mathlib.Analysis.Calculus.MeanValue
-- import Mathlib.Analysis.Calculus.Deriv.Slope
-- import Mathlib.Analysis.SpecialFunctions.Sqrt
-- import Mathlib.Tactic.FieldSimp
open ProfitSharing Filter Set
open scoped Topology
namespace Share
variable (d : Input)
def A := alpha d d.cost
def Z (x : ℝ) := gap d x * Real.sqrt (gap d x)
def W (x : ℝ) := sigma d * beta d / Z d x
def J (x : ℝ) := (A d - x)*capacity d x
def D (x : ℝ) := (A d - x)*W d x - capacity d x
theorem dh (x : ℝ) : HasDerivAt (gap d) (-2*x) x := by
  have h := ((hasDerivAt_id' x).pow 2).const_sub (beta d)
  convert h using 1
  norm_num
theorem dc (x : ℝ) (hx : 0 < gap d x) :
    HasDerivAt (capacity d) (W d x) x := by
  have q := Real.sqrt_pos.2 hx
  have v := (((hasDerivAt_id' x).div ((dh d x).sqrt hx.ne') q.ne').mul_const
      (sigma d)).const_add d.meanDemand
  convert v using 1
  unfold W Z
  rw [Real.sq_sqrt hx.le]
  field_simp
  ring_nf
  rw [show Real.sqrt (gap d x)^3 = gap d x * Real.sqrt (gap d x) by
    rw [show (3:ℕ)=2+1 from rfl,pow_succ,Real.sq_sqrt hx.le]]
  unfold gap
  ring
theorem dz (x : ℝ) (hx : 0 < gap d x) :
    HasDerivAt (Z d) (-3*x*Real.sqrt (gap d x)) x := by
  have q := Real.sqrt_pos.2 hx
  convert (dh d x).mul ((dh d x).sqrt hx.ne') using 1
  field_simp
  ring_nf
  rw [Real.sq_sqrt hx.le]
  ring
theorem dj (x : ℝ) (hx : 0 < gap d x) : HasDerivAt (J d) (D d x) x := by
  convert ((hasDerivAt_id' x).const_sub (A d)).mul (dc d x hx) using 1
  unfold D
  ring
theorem dd (x : ℝ) (hx : 0 < gap d x) (hx' : x ≤ A d) (hA : 0 < gap d (A d)) :
    ∃ r : ℝ, HasDerivAt (D d) r x ∧ r ≤ 0 := by
  have q := Real.sqrt_pos.2 hx
  have hz : 0 < Z d x := mul_pos hx q
  have dw : HasDerivAt (W d)
      ((0 * Z d x - sigma d * beta d * (-3*x*Real.sqrt (gap d x))) / Z d x ^2) x :=
    (hasDerivAt_const x (sigma d * beta d)).div (dz d x hx) hz.ne'
  refine ⟨_,(((hasDerivAt_id' x).const_sub (A d)).mul dw).sub (dc d x hx),?_⟩
  have sign : 0 ≤ 2*gap d x - 3*x*(A d-x) := by
    by_cases neg : x ≤ 0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.2 hx')]
    · unfold gap at *
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 (show x ≤ 2*A d by linarith))]
  have hb : 0 ≤ beta d := by unfold gap at hx; nlinarith [sq_nonneg x]
  have test := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (d.demandSq-d.meanDemand^2))
    hb) q.le) sign
  change 0 ≤ sigma d * beta d * Real.sqrt (gap d x) * _ at test
  unfold W
  convert div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr test) (sq_nonneg (Z d x)) using 1
  field_simp
  unfold Z
  ring
theorem right (f : ℝ → ℝ) {x m r : ℝ} (h : x < m) (df : HasDerivAt f r x)
    (opt : ∀ y ∈ Icc x m, f y ≤ f x) : r ≤ 0 := by
  apply le_of_tendsto df.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (sub_pos.mpr h))] with z hz hm
  have hz' : 0 < z := hz
  have hm' : z < m-x := hm
  have hf := opt (x+z) ⟨by linarith,by linarith⟩
  simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hz'.le) (sub_nonpos.2 hf)
theorem span (hd : ProfitSharing.model.accepts d) (w : ℝ) (hw : uniqueResponse d w)
    (x : ℝ) (hx : alpha d w ≤ x ∧ x ≤ A d) :
    0 < gap d x ∧ 0 < capacity d x := by
  have f := hd.2.2.2.2.2.1
  have h := hw.1.2
  have r : wholesaleRange d (d.meanPrice/2-x) := by
    unfold A alpha at hx
    exact ⟨by linarith,by linarith⟩
  simpa only [show alpha d (d.meanPrice/2-x) = x by unfold alpha; ring] using f _ r
theorem check (hd : ProfitSharing.model.accepts d) (w : ℝ) (hw : uniqueResponse d w)
    (x : ℝ) (hx : alpha d w ≤ x ∧ x ≤ A d) :
    0 < gap d x ∧ capacity d x * Z d x ≠ 0 ∧
    0 ≤ 1-retained d x ∧ 1-retained d x ≤ 1 := by
  obtain ⟨h,g⟩ := span d hd w hw x hx
  have hz : 0 < Z d x := mul_pos h (Real.sqrt_pos.2 h)
  obtain ⟨w',hw',hc⟩ := hd.2.2.2.2.2.2
  have ec := wholesaleEndpointIsUnique hw' hw
  subst w'
  have ha : alpha d w < A d := sub_lt_sub_left hc _
  have hA := (span d hd w hw (A d) ⟨ha.le,le_rfl⟩).1
  have hh := (span d hd w hw (alpha d w) ⟨le_rfl,ha.le⟩).1
  have opt : D d (alpha d w) ≤ 0 := by
    apply right _ ha (dj d _ hh)
    intro y hy
    have r : wholesaleRange d (d.meanPrice/2-y) := by
      have e := hw.1.2
      change alpha d w ≤ y ∧ y ≤ A d at hy
      unfold A alpha at hy
      exact ⟨by linarith,by linarith⟩
    have best : wholesaleProfit d (d.meanPrice/2-y) ≤ wholesaleProfit d w := by
      by_cases e : d.meanPrice/2-y = w
      · rw [e]
      · exact (hw.2 _ r e).le
    unfold J A alpha
    unfold wholesaleProfit alpha at best
    rw [show d.meanPrice/2-(d.meanPrice/2-y) = y by ring] at best
    convert best using 2 <;> ring
  have slope (u : ℝ) (hu : u ∈ Icc (alpha d w) (A d)) :
      ∃ r, HasDerivAt (D d) r u ∧ r ≤ 0 := dd d u (span d hd w hw u hu).1 hu.2 hA
  have anti : AntitoneOn (D d) (Icc (alpha d w) (A d)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro u hu
      obtain ⟨_,du,_⟩ := slope u hu
      exact du.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,du,_⟩ := slope u (interior_subset hu)
      exact du.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_,du,s⟩ := slope u (interior_subset hu)
      rw [du.deriv];exact s
  have bound := (anti (left_mem_Icc.mpr ha.le) hx hx.1).trans opt
  have hb : 0 ≤ beta d := by unfold gap at h; nlinarith [sq_nonneg x]
  refine ⟨h,(mul_pos g hz).ne',sub_nonneg.mpr ?_,sub_le_self _ ?_⟩
  · unfold D W at bound
    have b := (div_le_iff hz).1 (by simpa only [← mul_div_assoc] using (sub_nonpos.1 bound) :
      (A d - x)*(sigma d * beta d)/Z d x ≤ capacity d x)
    exact (div_le_one (mul_pos g hz)).2 (by rw [mul_assoc (d.meanPrice/2-d.cost-x)];exact b)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hx.2) hd.2.2.2.1.le) hb) (mul_pos g hz).le
theorem capForm (a : ℝ) :
    d.meanDemand + a * Real.sqrt (d.demandSq-d.meanDemand^2) /
      Real.sqrt (d.priceSq/4 - a^2) = capacity d a := by
  unfold capacity sigma gap beta
  rw [div_mul_eq_mul_div]
theorem retForm (a : ℝ) :
    ((d.meanPrice/2-a-d.cost)*Real.sqrt (d.demandSq-d.meanDemand^2)*(d.priceSq/4))/
      (capacity d a * (d.priceSq/4-a^2) * Real.sqrt (d.priceSq/4-a^2)) = retained d a := by
  unfold retained sigma gap beta
  rw [ mul_assoc (capacity d a)]
  rw [show d.meanPrice/2-a-d.cost = d.meanPrice/2-d.cost-a by ring]
theorem sameRows (p : GParam) (hd : ProfitSharing.model.accepts d) (x : Result × ℝ) :
    (submitted p).feasible d x ↔ uniqueResponse d x.2 ∧
      (alpha d x.2 ≤ x.1.alpha ∧ x.1.alpha ≤ A d) ∧
      x.1 = ProfitSharing.model.observe d (x.1.alpha,x.2) := by
  simp only [submitted,capForm,retForm,← sq]
  constructor
  · rintro ⟨⟨a,b,m⟩,_,e,h,t,u,r⟩
    obtain ⟨z,hz,_⟩ := hd.2.2.2.2.2.2
    have eq : x.2 = z := by
      by_contra ne
      exact (not_lt_of_ge (show wholesaleProfit d z ≤ wholesaleProfit d x.2 from
        m z hz.1)) (hz.2 _ ⟨a.le,b⟩ ne)
    refine ⟨eq.symm ▸ hz,h,?_⟩
    change Result.mk _ _ _ _ _ = Result.mk _ _ _ _ _
    congr 1 <;> first | exact t | exact u | exact r | exact e
  · rintro ⟨hu,h,e⟩
    obtain ⟨z,hz,hc⟩ := hd.2.2.2.2.2.2
    have eq := wholesaleEndpointIsUnique hz hu
    subst z
    refine ⟨⟨hc,hu.1.2,?_⟩,?_,congrArg Result.endpointConvention e,h,
      congrArg Result.price e,congrArg Result.quantity e,congrArg Result.recovered e⟩
    · intro w hw
      by_cases he : w=x.2
      · rw [he]
      · exact (hu.2 w hw he).le
    · intro a ha
      obtain ⟨g,b,s⟩ := check d hd x.2 hu a ha
      exact ⟨g,by rw [mul_assoc]; exact b,s⟩
theorem profit (p : GParam) (x : Result × ℝ) :
    (submitted p).value d x = retailValue d x.1.alpha := by
  simp only [submitted,capForm,retForm,←sq]
  rfl
end Share
open Share
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=submitted p) rfl
  · intro d hd x h
    let y := ((gold p).observe d x,x.2)
    exact ⟨y,(sameRows d p hd y).mpr ⟨h.1,h.2,rfl⟩,rfl,profit d p y⟩
  · intro d hd x h
    obtain ⟨a,b,e⟩ := (sameRows d p hd x).mp h
    exact ⟨(x.1.alpha,x.2),⟨a,b⟩,e.symm,(profit d p x).symm⟩

namespace GeneralShare
variable (d : Input)
theorem ddStrict (hs : 0 < sigma d) (x : ℝ) (hx : 0 < gap d x) (hx' : x ≤ A d) (hA : 0 < gap d (A d)) :
    ∃ r : ℝ, HasDerivAt (D d) r x ∧ r < 0 := by
  have q := Real.sqrt_pos.2 hx
  have hz : 0 < Z d x := mul_pos hx q
  have dw : HasDerivAt (W d)
      ((0 * Z d x - sigma d * beta d * (-3*x*Real.sqrt (gap d x))) / Z d x ^2) x :=
    (hasDerivAt_const x (sigma d * beta d)).div (dz d x hx) hz.ne'
  refine ⟨_,(((hasDerivAt_id' x).const_sub (A d)).mul dw).sub (dc d x hx),?_⟩
  have sign : 0 < 2*gap d x - 3*x*(A d-x) := by
    by_cases neg : x ≤ 0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.2 hx')]
    · unfold gap at *
      nlinarith [mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 (show x ≤ 2*A d by linarith))]
  have hb : 0 < beta d := by unfold gap at hx; nlinarith [sq_nonneg x]
  have test := mul_pos (mul_pos (mul_pos hs hb) q) sign
  unfold W
  convert div_neg_of_neg_of_pos (neg_neg_of_pos test) (sq_pos_of_pos hz) using 1
  field_simp
  unfold Z
  ring
/- The Chinese problem evaluates the capacity at every wholesale candidate.
   No assumption on sigma, moment support or uniqueness is made below. -/
def Defined := ∀ v, wholesaleRange d v → 0 < gap d (alpha d v)
def Best (w : ℝ) := wholesaleRange d w ∧
    ∀ v, wholesaleRange d v → wholesaleProfit d v ≤ wholesaleProfit d w
def Allowed (w : ℝ) := d.cost < w ∧ Best d w ∧
    ∀ u ∈ Icc (alpha d w) (A d), capacity d u * Z d u ≠ 0
theorem gapBetween (h : Defined d) (w : ℝ) (hw : wholesaleRange d w)
    (u : ℝ) (hu : u ∈ Icc (alpha d w) (A d)) : 0 < gap d u := by
  have e := hw.2
  have r : wholesaleRange d (d.meanPrice/2-u) := by
    change alpha d w ≤ u ∧ u ≤ A d at hu
    unfold A alpha at hu
    exact ⟨by linarith,by linarith⟩
  simpa only [show alpha d (d.meanPrice/2-u) = u by unfold alpha; ring] using h _ r
theorem capMono (h : Defined d) (w : ℝ) (hw : wholesaleRange d w) :
    MonotoneOn (capacity d) (Icc (alpha d w) (A d)) := by
  have der (y : ℝ) (hy : y ∈ Icc (alpha d w) (A d)) :=
    dc d y (gapBetween d h w hw y hy)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro u hu
    exact (der u hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (der u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have v := interior_subset hu
    have g := gapBetween d h w hw u v
    have b : 0 ≤ beta d := by unfold gap at g; nlinarith [sq_nonneg u]
    rw [(der u v).deriv]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) b)
      (mul_nonneg g.le (Real.sqrt_nonneg _))
theorem positiveSpan (h : Defined d) (w : ℝ) (hw : Allowed d w)
    (u : ℝ) (hu : u ∈ Icc (alpha d w) (A d)) : 0 < capacity d u := by
  have ha : alpha d w < A d := sub_lt_sub_left hw.1 _
  have hc := hw.2.1.1.1.trans hw.2.1.1.2
  have atCost := hw.2.1.2 d.cost ⟨le_rfl,hc⟩
  have profit : 0 ≤ (w - d.cost) * capacity d (alpha d w) := by
    simpa only [wholesaleProfit,sub_self,zero_mul] using atCost
  have low : 0 ≤ capacity d (alpha d w) := by
    by_contra! bad
    exact (not_lt_of_ge profit) (mul_neg_of_pos_of_neg (sub_pos.mpr hw.1) bad)
  have c := low.trans (capMono d h w hw.2.1.1 (left_mem_Icc.mpr ha.le) hu hu.1)
  exact c.lt_of_ne (fun eq => hw.2.2 u hu (by rw [←eq,zero_mul]))
theorem optRight (h : Defined d) (w : ℝ) (hw : Best d w)
    (hc : d.cost < w) : D d (alpha d w) ≤ 0 := by
  have ha : alpha d w < A d := sub_lt_sub_left hc _
  apply right _ ha (dj d _ (h w hw.1))
  intro y hy
  have r : wholesaleRange d (d.meanPrice/2-y) := by
    have e := hw.1.2
    change alpha d w ≤ y ∧ y ≤ A d at hy
    unfold A alpha at hy
    exact ⟨by linarith,by linarith⟩
  have best := hw.2 _ r
  unfold J A alpha
  unfold wholesaleProfit alpha at best
  rw [show d.meanPrice/2-(d.meanPrice/2-y) = y by ring] at best
  convert best using 2 <;> ring
theorem strictDirection (h : Defined d) (s : 0 < sigma d)
    {v w : ℝ} (hw : Best d w) (hv : wholesaleRange d v) (less : v < w) :
    wholesaleProfit d v < wholesaleProfit d w := by
  have ha : alpha d w < A d := sub_lt_sub_left (hv.1.trans_lt less) _
  have hv' : alpha d v ≤ A d := sub_le_sub_left hv.1 _
  have ha' : alpha d w < alpha d v := sub_lt_sub_left less _
  have bound := optRight d h w hw (hv.1.trans_lt less)
  have hh := gapBetween d h w hw.1
  have hA := hh _ (right_mem_Icc.mpr ha.le)
  have sd (u : ℝ) (hu : u ∈ Icc (alpha d w) (A d)) :=
    ddStrict d s u (hh u hu) hu.2 hA
  have anti : StrictAntiOn (D d) (Icc (alpha d w) (A d)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro u hu
      obtain ⟨_,du,_⟩ := sd u hu
      exact du.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,du,su⟩ := sd u (interior_subset hu)
      rw [du.deriv]; exact su
  have j (u : ℝ) (hu : u ∈ Icc (alpha d w) (alpha d v)) :=
    dj d u (hh u ⟨hu.1,hu.2.trans hv'⟩)
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (J d) (D d) ha'
    (fun z hz => (j z hz).continuousAt.continuousWithinAt)
    (fun z hz => j z ⟨hz.1.le,hz.2.le⟩)
  have neg : D d u < 0 := (anti (left_mem_Icc.mpr ha.le)
    ⟨hu.1.le,hu.2.le.trans hv'⟩ hu.1).trans_le bound
  rw [e] at neg
  have r : J d (alpha d v) < J d (alpha d w) := by
    exact sub_neg.mp (by simpa only [zero_mul] using
      (div_lt_iff (sub_pos.mpr ha')).mp neg)
  have cv (t : ℝ) : J d (alpha d t) = wholesaleProfit d t := by
    unfold J A wholesaleProfit alpha
    ring
  rwa [cv,cv] at r
theorem unique (h : Defined d) (w : ℝ) (hw : Allowed d w) : uniqueResponse d w := by
  refine ⟨hw.2.1.1,?_⟩
  intro z hz ne
  rcases (Real.sqrt_nonneg (d.demandSq-d.meanDemand^2)).eq_or_lt with zero|pos
  · have positive := positiveSpan d h w hw (alpha d w)
      (left_mem_Icc.mpr (sub_le_sub_left hw.1.le _))
    have eqS : sigma d = 0 := zero.symm
    have line (t : ℝ) : wholesaleProfit d t = (t-d.cost)*d.meanDemand := by
      simp [wholesaleProfit,capacity,eqS]
    have hp : 0 < d.meanDemand := by simpa [capacity,eqS] using positive
    have le := hw.2.1.2 _ hz
    rw [line,line] at le ⊢
    exact mul_lt_mul_of_pos_right
      ((le_of_mul_le_mul_right le hp).lt_of_ne (fun e => ne (by linarith))) hp
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact strictDirection d h pos hw.2.1 hz lt
    · have le := hw.2.1.2 _ hz
      by_contra! bad
      have x : Best d z := ⟨hz,fun u hu => (hw.2.1.2 u hu).trans bad⟩
      exact (not_lt_of_ge le) (strictDirection d h pos x hw.2.1.1 gt)
theorem checkAll (hd : Defined d) (w : ℝ) (hw : Allowed d w)
    (x : ℝ) (hx : alpha d w ≤ x ∧ x ≤ A d) :
    0 < gap d x ∧ capacity d x * Z d x ≠ 0 ∧
    0 ≤ 1-retained d x ∧ 1-retained d x ≤ 1 := by
  have h := gapBetween d hd w hw.2.1.1 x hx
  have g := positiveSpan d hd w hw x hx
  have hz : 0 < Z d x := mul_pos h (Real.sqrt_pos.2 h)
  have ha : alpha d w < A d := sub_lt_sub_left hw.1 _
  have hA := gapBetween d hd w hw.2.1.1 (A d) (right_mem_Icc.mpr ha.le)
  have opt := optRight d hd w hw.2.1 hw.1
  have slope (u : ℝ) (hu : u ∈ Icc (alpha d w) (A d)) :
      ∃ r, HasDerivAt (D d) r u ∧ r ≤ 0 := dd d u (gapBetween d hd w hw.2.1.1 u hu) hu.2 hA
  have anti : AntitoneOn (D d) (Icc (alpha d w) (A d)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro u hu
      obtain ⟨_,du,_⟩ := slope u hu
      exact du.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,du,_⟩ := slope u (interior_subset hu)
      exact du.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_,du,s⟩ := slope u (interior_subset hu)
      rw [du.deriv];exact s
  have bound := (anti (left_mem_Icc.mpr ha.le) hx hx.1).trans opt
  have hb : 0 ≤ beta d := by unfold gap at h; nlinarith [sq_nonneg x]
  refine ⟨h,(mul_pos g hz).ne',sub_nonneg.mpr ?_,sub_le_self _ ?_⟩
  · unfold D W at bound
    have b := (div_le_iff hz).1 (by simpa only [← mul_div_assoc] using (sub_nonpos.1 bound) :
      (A d - x)*(sigma d * beta d)/Z d x ≤ capacity d x)
    exact (div_le_one (mul_pos g hz)).2 (by rw [mul_assoc (d.meanPrice/2-d.cost-x)];exact b)
  · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hx.2) (Real.sqrt_nonneg _)) hb) (mul_pos g hz).le
theorem extension (p : GParam) (hd : Defined d) (x : Result × ℝ) :
    (submitted p).feasible d x ↔ Allowed d x.2 ∧
      (alpha d x.2 ≤ x.1.alpha ∧ x.1.alpha ≤ A d) ∧
      x.1 = ProfitSharing.model.observe d (x.1.alpha,x.2) := by
  simp only [submitted,capForm,retForm,← sq]
  constructor
  · rintro ⟨⟨a,b,m⟩,dom,e,h,t,u,r⟩
    refine ⟨⟨a,⟨⟨a.le,b⟩,m⟩,?_⟩,h,?_⟩
    · intro z hz
      unfold Z
      rw [← mul_assoc]
      exact (dom z hz).2.1
    · change Result.mk _ _ _ _ _ = Result.mk _ _ _ _ _
      congr 1 <;> first | exact t | exact u | exact r | exact e
  · rintro ⟨hw,h,e⟩
    refine ⟨⟨hw.1,hw.2.1.1.2,hw.2.1.2⟩,?_,congrArg Result.endpointConvention e,h,
      congrArg Result.price e,congrArg Result.quantity e,congrArg Result.recovered e⟩
    intro a ha
    obtain ⟨g,b,s⟩ := checkAll d hd x.2 hw a ha
    exact ⟨g,by rw [mul_assoc]; exact b,s⟩
/-- The only test before reading decisions is that the square root in the
    capacity is a strictly positive denominator over the wholesale menu.
    The response row is the ordinary weak argmax from the problem. -/
def paper (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with
    accepts := Defined
    feasible := fun d a => Allowed d a.2 ∧ alpha d a.2 ≤ a.1 ∧ a.1 ≤ A d}
theorem branch (p : GParam) (x : ℝ × ℝ)
    (h : (paper p).accepts d) (g : (paper p).feasible d x) : (gold p).feasible d x :=
  ⟨unique d h _ g.1,g.2⟩
theorem publicEffective (p : GParam) : PlanGraph.Equivalent (paper p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=paper p) (b:=submitted p) rfl
  · intro d hd x h
    let y := ((paper p).observe d x,x.2)
    exact ⟨y,(extension d p hd y).mpr ⟨h.1,h.2,rfl⟩,rfl,profit d p y⟩
  · intro d hd x h
    obtain ⟨a,b,e⟩ := (extension d p hd x).mp h
    exact ⟨(x.1.alpha,x.2),⟨a,b⟩,e.symm,(profit d p x).symm⟩
/- The two inequalities here are consequences of a valid answer, not
   restrictions on the equivalence in publicEffective. A price above cost
   is required by the statement. At the cost endpoint the capacity is
   nonnegative and occurs in the denominator of the retained share. -/
def Domain := Defined d ∧ d.cost < threshold d ∧ 0 < capacity d (A d)
theorem nearby (h : Domain d) :
    ∃ v, wholesaleRange d v ∧ 0 < wholesaleProfit d v := by
  have hc : wholesaleRange d d.cost := ⟨le_rfl,h.2.1.le⟩
  have cc : ContinuousAt (capacity d) (alpha d d.cost) := (dc d _ (h.1 _ hc)).continuousAt
  have fa : ContinuousAt (alpha d) d.cost := by
    exact continuousAt_const.sub continuousAt_id
  have pos : ∀ᶠ w in 𝓝[>] d.cost, 0 < capacity d (alpha d w) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi d.cost) (cc.comp fa)).eventually
      (eventually_gt_nhds h.2.2)
  have near : ∀ᶠ w in 𝓝[>] d.cost, w < threshold d :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h.2.1)
  obtain ⟨v,v1,v2,v3⟩ := (pos.and (near.and self_mem_nhdsWithin)).exists
  have gt : d.cost < v := v3
  exact ⟨v,⟨gt.le,v2.le⟩,mul_pos (sub_pos.mpr gt) v1⟩
theorem bestAllowed (h : Domain d) {w : ℝ} (b : Best d w) : Allowed d w := by
  obtain ⟨v,hv,hpos⟩ := nearby d h
  have good := hpos.trans_le (b.2 _ hv)
  have price : d.cost < w := b.1.1.lt_of_ne (fun e => by
    rw [← e,wholesaleProfit,sub_self,zero_mul] at good
    exact lt_irrefl _ good)
  have cp : 0 < capacity d (alpha d w) := by
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr price.le) bad)) good
  refine ⟨price,b,?_⟩
  intro u hu
  have cap := cp.trans_le (capMono d h.1 w b.1 (left_mem_Icc.mpr
    (sub_le_sub_left price.le _)) hu hu.1)
  have g := gapBetween d h.1 w b.1 u hu
  exact (mul_pos cap (mul_pos g (Real.sqrt_pos.mpr g))).ne'
theorem existsAllowed (h : Domain d) : ∃ w, Allowed d w := by
  have cont : ContinuousOn (wholesaleProfit d) (Icc d.cost (threshold d)) := by
    intro w hw
    have a : ContinuousAt (alpha d) w := by
      exact continuousAt_const.sub continuousAt_id
    have b : ContinuousAt (capacity d) (alpha d w) := (dc d _ (h.1 _ hw)).continuousAt
    have c : ContinuousAt (wholesaleProfit d) w :=
      (continuousAt_id.sub continuousAt_const).mul (b.comp a)
    exact c.continuousWithinAt
  obtain ⟨w,hw,hm⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.2.1.le) cont
  exact ⟨w,bestAllowed d h ⟨hw,fun _ hh => hm hh⟩⟩
theorem domainIff (h : Defined d) :
    Domain d ↔ ∃ w, Allowed d w := by
  refine ⟨existsAllowed d,?_⟩
  rintro ⟨w,hw⟩
  exact ⟨h,hw.1.trans_le hw.2.1.1.2,positiveSpan d h w hw _
      (right_mem_Icc.mpr (sub_le_sub_left hw.1.le _))⟩
theorem strictBest (h : Domain d) (w : ℝ) :
    uniqueResponse d w ↔ Best d w := by
  constructor
  · intro hu
    refine ⟨hu.1,?_⟩
    intro v hv
    by_cases e : v = w
    · exact le_of_eq (congrArg _ e)
    exact (hu.2 _ hv e).le
  · intro hb
    exact unique d h.1 w (bestAllowed d h hb)
theorem existsUniqueBest (h : Domain d) : ∃! w, Best d w := by
  obtain ⟨w,hw⟩ := existsAllowed d h
  exact ⟨w,hw.2.1,fun v hv => wholesaleEndpointIsUnique
    ((strictBest d h v).mpr hv) (unique d h.1 w hw)⟩
theorem originalDomain (p : GParam) (h : (gold p).accepts d) : Domain d := by
  have ht := h.2.2.2.2.1
  have rows := h.2.2.2.2.2.1
  exact ⟨fun w hw => (rows w hw).1, ht, (rows d.cost ⟨le_rfl,ht.le⟩).2⟩
/-- Keep the frozen reference feasible, observe and value definitions literally.
    Replace only the checker input predicate by the conditions needed for prices
    to be evaluated and for a contract to exist. -/
def full (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := Domain}
theorem frozenRows (p : GParam) (h : Domain d) (x : ℝ × ℝ) :
    (gold p).feasible d x ↔ (paper p).feasible d x :=
  ⟨fun g => ⟨bestAllowed d h ((strictBest d h x.2).mp g.1),g.2⟩,branch d p x h.1⟩
theorem fullEffective (p : GParam) : PlanGraph.Equivalent (full p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=full p) (b:=submitted p) rfl
  · intro d hd x h
    let y := ((full p).observe d x,x.2)
    have a := (frozenRows d p hd x).mp h
    exact ⟨y,(extension d p hd.1 y).mpr ⟨a.1,a.2,rfl⟩,rfl,profit d p y⟩
  · intro d hd x h
    obtain ⟨a,b,e⟩ := (extension d p hd.1 x).mp h
    exact ⟨(x.1.alpha,x.2),(frozenRows d p hd _).mpr ⟨a,b⟩,e.symm,(profit d p x).symm⟩
end GeneralShare
end
#print axioms effective
#print axioms GeneralShare.unique
#print axioms GeneralShare.checkAll
#print axioms GeneralShare.extension
#print axioms GeneralShare.branch
#print axioms GeneralShare.publicEffective
#check GeneralShare.publicEffective

#print axioms GeneralShare.domainIff
#print axioms GeneralShare.strictBest
#print axioms GeneralShare.existsUniqueBest
#print axioms GeneralShare.originalDomain
#print axioms GeneralShare.frozenRows
#print axioms GeneralShare.fullEffective
#check GeneralShare.fullEffective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check effective
#check GeneralShare.unique
#check GeneralShare.checkAll
#check GeneralShare.extension
#check GeneralShare.branch
#check GeneralShare.publicEffective
#check GeneralShare.domainIff
#check GeneralShare.strictBest
#check GeneralShare.existsUniqueBest
#check GeneralShare.originalDomain
#check GeneralShare.frozenRows
#check GeneralShare.fullEffective
