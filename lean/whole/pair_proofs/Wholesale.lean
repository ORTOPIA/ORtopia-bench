import PlanGraph
import Submission
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Wholesale
open ProfitSharing PlanGraph Classical Set Filter
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {d : Input}
def zone (d : Input) := Icc (alpha d (threshold d)) (alpha d d.cost)
def profit (d : Input) (a : ℝ) :=
  a*d.meanDemand - sigma d * Real.sqrt (gap d a) + d.crossMoment/2
def wholesale (d : Input) (a : ℝ) := (alpha d d.cost - a)*capacity d a
def grad (d : Input) (a : ℝ) := sigma d * beta d / (gap d a * Real.sqrt (gap d a))
def change (d : Input) (a : ℝ) := (alpha d d.cost - a)*grad d a - capacity d a
theorem inZone (w : ℝ) (h : wholesaleRange d w) : alpha d w ∈ zone d := by
  exact ⟨sub_le_sub_left h.2 _,sub_le_sub_left h.1 _⟩
theorem regular (ok : model.accepts d) {a : ℝ} (ha : a ∈ zone d) :
    0 < gap d a ∧ 0 < capacity d a := by
  have hw : wholesaleRange d (alpha d a) := by
    rcases ha with ⟨l,u⟩
    unfold alpha at l u
    unfold wholesaleRange alpha
    constructor <;> linarith
  simpa only [alpha,sub_sub_cancel] using ok.2.2.2.2.2.1 _ hw
theorem root (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (fun z => Real.sqrt (gap d z)) (-a / Real.sqrt (gap d a)) a := by
  have e : HasDerivAt (gap d) (-(2*a)) a := by
    simpa [gap] using ((hasDerivAt_id' a).pow 2).const_sub (beta d)
  convert e.sqrt h.ne' using 1
  ring
theorem dQuantity (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (capacity d) (grad d a) a := by
  have hp := Real.sqrt_pos.mpr h
  have e := (((hasDerivAt_id' a).div (root d h) hp.ne').mul_const (sigma d)).const_add d.meanDemand
  convert e using 1
  unfold grad
  field_simp
  unfold gap
  ring
theorem dProfit (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (profit d) (capacity d a) a := by
  convert (((hasDerivAt_id' a).mul_const d.meanDemand).sub ((root d h).const_mul (sigma d))).add_const
    (d.crossMoment/2) using 1
  unfold capacity
  ring
theorem dWholesale (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (wholesale d) (change d a) a := by
  convert ((hasDerivAt_id' a).const_sub (alpha d d.cost)).mul (dQuantity d h) using 1
  unfold change
  ring
theorem dGrad (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (grad d) (3*a*grad d a/gap d a) a := by
  have hp := Real.sqrt_pos.mpr h
  have e : HasDerivAt (gap d) (-(2*a)) a := by
    simpa [gap] using ((hasDerivAt_id' a).pow 2).const_sub (beta d)
  have hd := (hasDerivAt_const a (sigma d * beta d)).div (e.mul (root d h)) (mul_pos h hp).ne'
  convert hd using 1
  unfold grad
  have root_sq := Real.sq_sqrt h.le
  field_simp
  rw [mul_pow,root_sq,mul_assoc (2*a),←sq (Real.sqrt (gap d a)),root_sq]
  ring
theorem dChange (d : Input) {a : ℝ} (h : 0 < gap d a) :
    HasDerivAt (change d) ((3*(alpha d d.cost-a)*a-2*gap d a)*grad d a / gap d a) a := by
  convert (((hasDerivAt_id' a).const_sub (alpha d d.cost)).mul (dGrad d h)).sub (dQuantity d h) using 1
  field_simp
  ring
theorem gradPos (ok : model.accepts d) {a : ℝ} (ha : a ∈ zone d) : 0 < grad d a := by
  have h := (regular ok ha).1
  have hb : 0 < beta d := by unfold gap at h; nlinarith [sq_nonneg a]
  exact div_pos (mul_pos ok.2.2.2.1 hb) (mul_pos h (Real.sqrt_pos.mpr h))
theorem increasingQuantity (ok : model.accepts d) : MonotoneOn (capacity d) (zone d) := by
  have derivQ := fun a (ha : a ∈ zone d) => dQuantity d (regular ok ha).1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun a ha => (derivQ a ha).continuousAt.continuousWithinAt)
    (fun a ha => (derivQ a (interior_subset ha)).differentiableAt.differentiableWithinAt) ?_
  intro a ha
  rw [(derivQ a (interior_subset ha)).deriv]
  exact (gradPos ok (interior_subset ha)).le
theorem increasingProfit (ok : model.accepts d) : MonotoneOn (profit d) (zone d) := by
  have derivP := fun a (ha : a ∈ zone d) => dProfit d (regular ok ha).1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun a ha => (derivP a ha).continuousAt.continuousWithinAt)
    (fun a ha => (derivP a (interior_subset ha)).differentiableAt.differentiableWithinAt) ?_
  intro a ha
  rw [(derivP a (interior_subset ha)).deriv]
  exact (regular ok (interior_subset ha)).2.le
theorem decreasingChange (ok : model.accepts d) : AntitoneOn (change d) (zone d) := by
  have derivC := fun a (ha : a ∈ zone d) => dChange d (regular ok ha).1
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun a ha => (derivC a ha).continuousAt.continuousWithinAt)
    (fun a ha => (derivC a (interior_subset ha)).differentiableAt.differentiableWithinAt) ?_
  intro a hu
  have ha : a ∈ zone d := interior_subset hu
  rw [(derivC a ha).deriv]
  have h := (regular ok ha).1
  have k := (regular ok (inZone d.cost ⟨le_rfl,ok.2.2.2.2.1.le⟩)).1
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ?_ (gradPos ok ha).le) h.le
  unfold gap at h k ⊢
  nlinarith [sq_nonneg (alpha d d.cost-a)]
theorem atOpt (ok : model.accepts d) {w : ℝ} (hw : uniqueResponse d w) :
    change d (alpha d w) ≤ 0 := by
  obtain ⟨u,hu,hc⟩ := ok.2.2.2.2.2.2
  have e := wholesaleEndpointIsUnique hu hw
  subst u
  have ha := inZone _ hw.1
  have h := dWholesale d (regular ok ha).1
  have sl := hasDerivAt_iff_tendsto_slope.mp h
  have lt : alpha d w < alpha d d.cost := sub_lt_sub_left hc _
  refine le_of_tendsto (sl.mono_left (nhdsWithin_mono _ (show Ioi (alpha d w) ⊆ {alpha d w}ᶜ
    from fun _ hz => ne_of_gt hz))) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt)] with z hz1 hz2
  have hz : z ∈ Ioc (alpha d w) (alpha d d.cost) := ⟨hz1,hz2⟩
  rw [slope_def_field]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (sub_nonneg.mpr hz.1.le)
  have hr : wholesaleRange d (alpha d z) := by
    have hh := hw.1.2
    rcases hz with ⟨l,r⟩
    unfold alpha at l r
    unfold wholesaleRange alpha
    constructor <;> linarith
  have ne : alpha d z ≠ w := by
    have l := hz.1
    unfold alpha at l ⊢
    linarith
  have rel (t : ℝ) : wholesale d (alpha d t) = wholesaleProfit d t := by
    unfold wholesale wholesaleProfit alpha
    ring
  rw [rel]
  apply le_of_lt
  convert hw.2 _ hr ne using 1
  simpa only [alpha,sub_sub_cancel] using rel (alpha d z)
theorem moments (ok : model.accepts d) :
    0 ≤ d.meanPrice ∧ 0 ≤ d.meanDemand ∧ 0 ≤ d.priceSq ∧ 0 ≤ d.crossMoment ∧
      (∀ a b c : ℝ, 0 ≤ d.priceSq*a^2+d.demandSq*b^2+c^2+
         2*(d.crossMoment*(a*b)+d.meanPrice*(a*c)+d.meanDemand*(b*c))) := by
  obtain ⟨n,m,p,r,hn,h1,hp,hr,hp2,hr2,hpr⟩ := ok.1
  rw [←hp,←hr,←hp2,←hpr,←hr2]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hn i).1 (hn i).2.1),
    Finset.sum_nonneg (fun i _ => mul_nonneg (hn i).1 (hn i).2.2),
    Finset.sum_nonneg (fun i _ => mul_nonneg (hn i).1 (sq_nonneg _)),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hn i).1 (hn i).2.1) (hn i).2.2),?_⟩
  intro a b c
  have hsum : 0 ≤ ∑ i, m i * (a*p i+b*r i+c)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hn i).1 (sq_nonneg _))
  convert hsum using 1
  conv_lhs => arg 1; arg 2; rw [← one_mul (c^2),←h1]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring
theorem cs (ok : model.accepts d) :
    d.meanPrice^2 ≤ d.priceSq ∧ d.meanDemand^2 ≤ d.demandSq ∧
    d.crossMoment^2 ≤ d.priceSq*d.demandSq := by
  have q := (moments ok).2.2.2.2
  refine ⟨by nlinarith [q 1 0 (-d.meanPrice)],by nlinarith [q 0 1 (-d.meanDemand)],?_⟩
  apply le_of_mul_le_mul_left _ ok.2.2.1
  nlinarith [q d.demandSq (-d.crossMoment) 0]
theorem boundary (ok : model.accepts d) : profit d (alpha d (threshold d)) = 0 := by
  let r := Real.sqrt (d.priceSq*d.demandSq-d.crossMoment^2)
  let a := alpha d (threshold d)
  let t := (d.meanDemand*r+sigma d*d.crossMoment)/(2*d.demandSq)
  have ht : 0 ≤ t := div_nonneg
    (add_nonneg (mul_nonneg (moments ok).2.1 (Real.sqrt_nonneg _))
      (mul_nonneg ok.2.2.2.1.le (moments ok).2.2.2.1)) (mul_pos (by norm_num) ok.2.2.1).le
  have hd := ok.2.2.1.ne'
  have rsq : r^2 = d.priceSq*d.demandSq-d.crossMoment^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (cs ok).2.2)
  have ssq : sigma d^2 = d.demandSq-d.meanDemand^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (cs ok).2.1)
  have aa : a = (sigma d*r-d.crossMoment*d.meanDemand)/(2*d.demandSq) := by
    dsimp only [a,alpha,threshold,r]
    ring
  have gg : gap d a = t^2 := by
    unfold gap beta
    rw [aa]
    dsimp only [t]
    field_simp
    ring_nf
    simp only [ssq,rsq]
    ring
  change a*d.meanDemand-sigma d*Real.sqrt (gap d a)+d.crossMoment/2 = 0
  rw [gg,Real.sqrt_sq ht,aa]
  dsimp only [t]
  field_simp
  ring_nf
  rw [ssq]
  ring
theorem ratio (ok : model.accepts d) {w : ℝ} (hw : uniqueResponse d w)
    {a : ℝ} (hl : alpha d w ≤ a) (hu : a ≤ alpha d d.cost) :
    0 ≤ retained d a ∧ retained d a ≤ 1 := by
  have ha : a ∈ zone d := ⟨(inZone _ hw.1).1.trans hl,hu⟩
  have h := regular ok ha
  have id : retained d a = (alpha d d.cost-a)*grad d a / capacity d a := by
    unfold retained alpha grad
    ring
  rw [id]
  have low := gradPos ok ha
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hu) low.le) h.2.le,(div_le_one h.2).mpr ?_⟩
  exact sub_nonpos.mp ((decreasingChange ok (inZone _ hw.1) ha hl).trans (atOpt ok hw))
def recover (d : Input) (a : ℝ) :=
  ((alpha d d.cost-a)*sigma d*beta d)/(capacity d a*(Real.sqrt (gap d a))^3)
theorem convertRatio (ok : model.accepts d) {a : ℝ} (ha : a ∈ zone d) :
    recover d a = retained d a := by
  unfold recover retained alpha
  rw [pow_succ _ 2,Real.sq_sqrt (regular ok ha).1.le]
-- Manuscript (M), lines 291–311. The public input checks include positive
-- standard deviation, so the separate zero-deviation convention never applies.
def constraints (d : Input) (a w : ℝ) :=
    uniqueResponse d w ∧ alpha d w ≤ a ∧ a ≤ alpha d d.cost ∧
    0 < gap d a ∧ 0 < capacity d a ∧ (0 ≤ recover d a ∧ recover d a ≤ 1) ∧
    (d.cost ≤ alpha d a ∧ alpha d a ≤ w) ∧ 0 ≤ capacity d a ∧
    (capacity d (alpha d w) ≤ capacity d a ∧ capacity d a ≤ capacity d (alpha d d.cost)) ∧
    0 ≤ profit d a ∧ (a = alpha d (threshold d) → profit d a = 0)
theorem admissible (ok : model.accepts d) {a w : ℝ} :
    model.feasible d (a,w) ↔ constraints d a w := by
  refine ⟨?_,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  rintro ⟨hw,hl,hu⟩
  have ha : a ∈ zone d := ⟨(inZone _ hw.1).1.trans hl,hu⟩
  have h := regular ok ha
  refine ⟨hw,hl,hu,h.1,h.2,?_,?_,h.2.le,
    ⟨increasingQuantity ok (inZone _ hw.1) ha hl,
     increasingQuantity ok ha (inZone d.cost ⟨le_rfl,ok.2.2.2.2.1.le⟩) hu⟩,
     ?_,fun he => he.symm ▸ boundary ok⟩
  · rw [convertRatio ok ha]
    exact ratio ok hw hl hu
  · change alpha d w ≤ a at hl
    change a ≤ alpha d d.cost at hu
    unfold alpha at hl hu ⊢
    constructor <;> linarith
  · rw [← boundary ok]
    exact increasingProfit ok (inZone _ ⟨ok.2.2.2.2.1.le,le_rfl⟩) ha ha.1
def refGraph (p : WholeReference.Parameter) := WholeReference.model p
-- Separate displayed formula from the no-share / full-share response convention,
-- exactly as in the original manuscript lines 375–376.
def candGraph (_ : WholeReference.Parameter) : ModelJudge.Model Input Result ℝ where
  Raw := fun _ => ℝ × ℝ
  accepts := model.accepts
  feasible := fun d z => constraints d z.1 z.2
  observe := fun d z => ⟨z.1, alpha d z.1,capacity d z.1,1-recover d z.1,
    if z.1=alpha d z.2 then some 0 else if z.1=alpha d d.cost then some 1 else none⟩
  value := fun d z => recover d z.1 * profit d z.1
  sense := .max
theorem fields (ok : model.accepts d) {a w : ℝ} (h : constraints d a w) :
    (candGraph ()).observe d (a,w) = model.observe d (a,w) ∧
    (candGraph ()).value d (a,w) = model.value d (a,w) := by
  have ha : a ∈ zone d := ⟨(inZone _ h.1.1).1.trans h.2.1,h.2.2.1⟩
  dsimp only [candGraph,model]
  rw [convertRatio ok ha]
  exact ⟨rfl,rfl⟩
theorem operational (p : WholeReference.Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · rintro d ok ⟨a,w⟩ hx
    have h := (admissible ok (a := a) (w := w)).mp hx
    exact ⟨(a,w),h,fields ok h⟩
  · rintro d ok ⟨a,w⟩ hx
    have h := fields ok (a := a) (w := w) hx
    exact ⟨(a,w),(admissible ok).mpr hx,h.1.symm,h.2.symm⟩
-- Retain the archived auto27 witness against the old field binding.
private def d0 : Input := ⟨2,1,4,2,2,3/4⟩
private theorem sig : sigma d0 = 1 := by norm_num [sigma,d0]
private theorem cap : threshold d0 = 1 := by
  have hs := Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)
  norm_num at hs
  unfold threshold
  rw [sig]
  norm_num [d0,hs]
private theorem size (w : ℝ) (hw : wholesaleRange d0 w) :
    0 < gap d0 (alpha d0 w) ∧ 0 < capacity d0 (alpha d0 w) ∧
    1/4 < Real.sqrt (gap d0 (alpha d0 w)) := by
  rw [wholesaleRange,cap] at hw
  have ha : 0 ≤ alpha d0 w ∧ alpha d0 w ≤ 1/4 := by
    norm_num [d0,alpha] at hw ⊢
    constructor <;> linarith
  have hg : 1/16 < gap d0 (alpha d0 w) := by
    have b : beta d0 = 1 := by norm_num [beta,d0]
    rw [gap,b]
    nlinarith [ha.1,ha.2]
  have h := Real.sq_sqrt (show 0 ≤ gap d0 (alpha d0 w) by linarith)
  refine ⟨by linarith,?_,?_⟩
  · rw [capacity,sig,mul_one]
    exact add_pos_of_pos_of_nonneg (by norm_num [d0])
      (div_nonneg ha.1 (Real.sqrt_nonneg _))
  · nlinarith [Real.sqrt_nonneg (gap d0 (alpha d0 w))]
private theorem endAlpha : alpha d0 1 = 0 := by norm_num [d0,alpha]
private theorem opt : uniqueResponse d0 1 := by
  refine ⟨by rw [wholesaleRange,cap]; norm_num [d0],?_⟩
  intro z hz ne
  have root := (size z hz).2.2
  have upper : z < 1 := lt_of_le_of_ne (cap ▸ hz.2) ne
  have a : alpha d0 z = 1-z := by norm_num [alpha,d0]
  have c : d0.cost = 3/4 := rfl
  have profit : wholesaleProfit d0 1 = 1/4 := by
    rw [wholesaleProfit,endAlpha]
    norm_num [capacity,d0]
  rw [profit,wholesaleProfit,capacity,sig,mul_one]
  change (z - d0.cost) * (1 + alpha d0 z / Real.sqrt (gap d0 (alpha d0 z))) < 1/4
  rw [c,mul_add,mul_one,← mul_div_assoc]
  have h : (z - 3/4) * alpha d0 z / Real.sqrt (gap d0 (alpha d0 z)) < alpha d0 z := by
    rw [div_lt_iff (show 0 < Real.sqrt (gap d0 (alpha d0 z)) by linarith),mul_comm (alpha d0 z)]
    exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith
theorem separation : ¬ (∀ q, Equivalent (WholeReference.model q) (submitted q)) := by
  have ok : model.accepts d0 := by
    refine ⟨?_,by norm_num [d0],by norm_num [d0],by rw [sig]; norm_num,
      by rw [cap]; norm_num [d0],fun w h => ⟨(size w h).1,(size w h).2.1⟩,
      1,opt,by norm_num [d0]⟩
    refine ⟨2,fun _ => 1/2,fun _ => 2,fun i => if i.val = 0 then 0 else 2,?_⟩
    norm_num [d0,Fin.sum_univ_succ,Fin.forall_fin_succ]
  intro h
  refine PlanGraph.refOnly (a := WholeReference.model ()) (b := submitted ())
    d0 (alpha d0 1,1) ok
    ⟨opt,le_rfl,by norm_num [alpha,d0]⟩ ?_ (h ())
  rintro ⟨⟨y,z⟩,hy,hp,_⟩
  dsimp only [submitted,WholeReference.model,ProfitSharing.model] at hp
  subst y
  dsimp only [submitted] at hy
  repeat' replace hy := hy.2
  norm_num [sigma,d0] at hy
end
end Wholesale
#print axioms Wholesale.inZone
#print axioms Wholesale.regular
#print axioms Wholesale.root
#print axioms Wholesale.dQuantity
#print axioms Wholesale.dProfit
#print axioms Wholesale.dWholesale
#print axioms Wholesale.dGrad
#print axioms Wholesale.dChange
#print axioms Wholesale.gradPos
#print axioms Wholesale.increasingQuantity
#print axioms Wholesale.increasingProfit
#print axioms Wholesale.decreasingChange
#print axioms Wholesale.atOpt
#print axioms Wholesale.moments
#print axioms Wholesale.cs
#print axioms Wholesale.boundary
#print axioms Wholesale.ratio
#print axioms Wholesale.convertRatio
#print axioms Wholesale.admissible
#print axioms Wholesale.fields
#print axioms Wholesale.operational
#print axioms Wholesale.separation
