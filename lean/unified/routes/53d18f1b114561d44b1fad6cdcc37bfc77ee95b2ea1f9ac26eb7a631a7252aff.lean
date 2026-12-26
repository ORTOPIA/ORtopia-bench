import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- import Mathlib.MeasureTheory.Integral.Lebesgue
-- import Mathlib.Analysis.Calculus.MeanValue
-- import Mathlib.Topology.Order.IntermediateValue
-- import Mathlib.Algebra.Order.BigOperators.Group.Finset
open scoped BigOperators NNReal ENNReal
open Set Filter MeasureTheory Topology
namespace Waiting
variable {p : GParam}
abbrev tape (d : GInput p) (f g : p.History → ℝ) :=
  fun i => d.arrivalSumTo i f - d.timeIntegralTo i g

/-- Unrelated to a particular policy. A strict-prefix arrival tape is
left continuous. With nonnegative outflow it cannot increase past
the balance just after the most recent strictly positive input. -/
structure Laws (d : GInput p) : Prop where
  prefixLimit : ∀ f g, (∀ i, g i = 0 ∨ g i = 1) →
    d.pre (tape d f g) = tape d f g
  lastCredit : ∀ f g, (∀ i, g i = 0 ∨ g i = 1) → ∀ j, tape d f g j ≤ 0 ∨
    ∃ i, 0 < f i ∧ tape d f g j ≤ tape d f g i + f i
  threshold : ∃ L, 0 < L ∧ d.waitCost L = d.usage d.cap
  costs : ∀ a b, 0 ≤ a → a < b → d.waitCost a < d.waitCost b
  utilities : ∀ a, 0 ≤ a → a ≤ d.cap → d.usage a ≤ d.usage d.cap
  tail : ∀ f g, (∀ t, 0 < t → f t = g t) → d.limitInferior f = d.limitInferior g

def duration (d : GInput p) (q : ℝ) :=
  if q < d.marginal d.cap then d.cap else d.inverse q

def enter (d : GInput p) (x : GPlan p) (i : p.History) :=
  let t := duration d (x.price i)
  if d.usage t - x.price i * t - d.waitCost (d.pre x.work i) ≥ 0 then t else 0

def valid (d : GInput p) : Prop :=
    ((d.rate ≥ 0) ∧ (d.cap > 0) ∧ ((d.usage 0) = 0) ∧ ((d.waitCost 0) = 0) ∧ ((d.marginal d.cap) ≥ 0)) ∧
    (∀ v0 : ℝ, (((0 ≤ v0) ∧ (v0 ≤ d.cap)) → (((d.usage v0) ≥ 0) ∧ ((d.marginal v0) ≥ 0) ∧ ((d.marginal v0) ≤ (d.marginal 0)) ∧ ((d.inverse (d.marginal v0)) = v0)))) ∧
    (∀ v0 : ℝ, ((((d.marginal d.cap) ≤ v0) ∧ (v0 ≤ (d.marginal 0))) → ((0 ≤ (d.inverse v0)) ∧ ((d.inverse v0) ≤ d.cap) ∧ ((d.marginal (d.inverse v0)) = v0))))

theorem feas (d : GInput p) (ha : valid d) (h : Laws d) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨pr,ad,w0⟩,bound,eq⟩
    obtain ⟨L,hl,e⟩ := h.threshold
    let g := fun i => if d.pre x.work i > 0 then (1:ℝ) else 0
    have a : x.work = tape d (enter d x) g := funext eq
    have b : d.pre x.work = x.work := by
      rw [a]
      apply h.prefixLimit
      intro i; dsimp only [g]; split <;> simp
    have cap := ha.1.2.1
    have credit (i) (hi : 0 < enter d x i) : x.work i + enter d x i ≤ L + d.cap := by
      have hd : 0 ≤ duration d (x.price i) ∧ duration d (x.price i) ≤ d.cap := by
        unfold duration
        split
        · exact ⟨cap.le,le_rfl⟩
        · next hq =>
            have hw := ha.2.2 _ ⟨le_of_not_gt hq,(bound i).2.1⟩
            exact ⟨hw.1,hw.2.1⟩
      unfold enter at hi ⊢
      dsimp only at hi ⊢
      split at hi
      · next hc =>
          rw [if_pos hc]
          rw [b] at hc
          apply add_le_add _ hd.2
          by_contra hn
          have j := h.costs L _ hl.le (lt_of_not_ge hn)
          have u := h.utilities _ hd.1 hd.2
          have nn := mul_nonneg (bound i).1 hd.1
          linarith
      · exact False.elim ((lt_irrefl _) hi)
    have upper (i) : x.work i ≤ L + d.cap := by
      have n : ∀ j, g j = 0 ∨ g j = 1 := by intro j; dsimp only [g]; split <;> simp
      rcases h.lastCredit (enter d x) g n i with z|⟨j,hj,le⟩
      · rw [← a] at z; exact z.trans (add_nonneg hl.le cap.le)
      · rw [← a] at le; exact le.trans (credit j hj)
    refine ⟨⟨pr,ad,fun i => ⟨(bound i).1,(bound i).2.1⟩⟩,
      ⟨by rw [← b]; exact w0,w0⟩,?_,L,hl,e,?_⟩
    · intro i
      refine ⟨(congrFun b i).symm,?_⟩
      have he := eq i
      rw [b] at he ⊢
      exact he
    · intro i
      change 0 ≤ d.pre x.work i ∧ d.pre x.work i ≤ L + d.cap ∧
        d.pre x.work i + enter d x i ≤ L + d.cap
      rw [b]
      refine ⟨(bound i).2.2,upper i,?_⟩
      by_cases j : 0 < enter d x i
      · exact credit i j
      · exact (add_le_of_nonpos_right (le_of_not_gt j)).trans (upper i)
  · rintro ⟨⟨pr,ad,q⟩,⟨_,w0⟩,eq,⟨L,_,_,bound⟩⟩
    have b : x.work = d.pre x.work := funext fun i => (eq i).1
    refine ⟨⟨pr,ad,w0⟩,fun i => ⟨(q i).1,(q i).2,?_⟩,?_⟩
    · rw [b]; exact (bound i).1
    · intro i
      have he := (eq i).2
      rw [← b] at he ⊢
      exact he

/- Work path indexed by a sample outcome and physical time. A locally
    finite point set allows irregular and arbitrarily large finite counts,
    including an arrival at zero and the empty path of the zero-rate case. -/
variable {Ω : Type}
abbrev panel (Ω : Type) : GParam := ⟨Ω × ℝ≥0, Ω⟩
abbrev H (Ω : Type) := Ω × ℝ≥0
def pt (w : Ω) (t : ℝ) : H Ω := (w,t.toNNReal)

structure Stream (Ω : Type) where
  arrivals : Ω → Set ℝ
  finite : ∀ w t, (arrivals w ∩ Ico 0 t).Finite

def past (A : Stream Ω) (w : Ω) (t : ℝ) := (A.finite w t).toFinset

theorem member (A : Stream Ω) (w : Ω) (t i : ℝ) :
    i ∈ past A w t ↔ i ∈ A.arrivals w ∧ 0 ≤ i ∧ i < t := by simp [past]

def income (A : Stream Ω) (w : Ω) (t : ℝ) (f : H Ω → ℝ) :=
  ∑ i in past A w t, f (pt w i)

theorem stable (A : Stream Ω) (w : Ω) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, past A w s = past A w t := by
  have ne : ∀ᶠ s in 𝓝 t, ∀ i ∈ past A w t, i < s :=
    (eventually_all_finset _).mpr (fun i hi => lt_mem_nhds ((member A w t i).mp hi).2.2)
  filter_upwards [ne.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hst
  apply Finset.ext
  intro i
  have h : s < t := hst
  constructor
  · intro hi
    obtain ⟨a,b,c⟩ := (member A w s i).mp hi
    exact (member A w t i).mpr ⟨a,b,c.trans h⟩
  · intro hi
    obtain ⟨a,b,_⟩ := (member A w t i).mp hi
    exact (member A w s i).mpr ⟨a,b,hs i hi⟩

def busy (g : ℝ → ℝ) (s t : ℝ) :=
  ∫⁻ u in Ico s t, ENNReal.ofReal (g u)
def service (g : ℝ → ℝ) (t : ℝ) := (busy g 0 t).toReal
def Binary (g : ℝ → ℝ) := ∀ t, g t = 0 ∨ g t = 1

theorem busyBound (g : ℝ → ℝ) (hg : Binary g) (s t : ℝ) :
    busy g s t ≤ ENNReal.ofReal (t-s) := by
  rw [← Real.volume_Ico, ← set_lintegral_one]
  apply lintegral_mono
  intro u
  rcases hg u with e|e <;> simp [e]

theorem increments (g : ℝ → ℝ) (hg : Binary g) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    service g s ≤ service g t ∧ service g t - service g s ≤ t - s := by
  have h : busy g 0 t = busy g 0 s + busy g s t := by
    unfold busy
    rw [← Ico_union_Ico_eq_Ico hs hst,lintegral_union measurableSet_Ico]
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx.2
  have fin (a b : ℝ) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (busyBound g hg a b)
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (busyBound g hg s t)
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at e
  unfold service
  rw [h, ENNReal.toReal_add (fin _ _) (fin _ _)]
  exact ⟨le_add_of_nonneg_right ENNReal.toReal_nonneg,by simpa only [add_sub_cancel_left] using e⟩

theorem serviceLeft (g : ℝ → ℝ) (hg : Binary g) (t : ℝ) (ht : 0 < t) :
    Tendsto (service g) (𝓝[<] t) (𝓝 (service g t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : ∀ᶠ s in 𝓝 t, t - ε < s := lt_mem_nhds (sub_lt_self _ he)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs0 hst
  have lt : s < t := hst
  obtain ⟨a,b⟩ := increments g hg s t (le_of_lt hs0) lt.le
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a)]
  linarith only [b,hs]

def before (f : H Ω → ℝ) (j : H Ω) : ℝ :=
  if 0 < (j.2:ℝ) then limUnder (𝓝[<] (j.2:ℝ)) (fun r => f (pt j.1 r)) else 0

def realize (A : Stream Ω) (d : GInput (panel Ω)) : GInput (panel Ω) :=
  {d with
    start := (d.start.1,0)
    point := pt
    pre := before
    arrivalSumTo := fun j f => income A j.1 j.2 f
    timeIntegralTo := fun j g => service (fun u => g (pt j.1 u)) j.2
    limitInferior := fun f => Filter.liminf f atTop}

theorem leftLimit (A : Stream Ω) (d : GInput (panel Ω)) (f g : H Ω → ℝ)
    (hg : ∀ j, g j = 0 ∨ g j = 1) :
    before (tape (realize A d) f g) = tape (realize A d) f g := by
  funext j
  rcases j with ⟨w,r⟩
  let t : ℝ := r
  let k := fun u => g (pt w u)
  have hk : Binary k := fun u => hg _
  change (if 0 < t then limUnder (𝓝[<] t)
    (fun s => income A w (s.toNNReal:ℝ) f - service k (s.toNNReal:ℝ)) else 0) =
      income A w t f - service k t
  split
  · rename_i ht
    apply Tendsto.limUnder_eq
    have a := (tendsto_const_nhds (x := income A w t f)).sub (serviceLeft k hk t ht)
    refine a.congr' ?_
    filter_upwards [stable A w t,(lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds] with s eq hs
    simp only [Real.coe_toNNReal s (le_of_lt hs),income,eq]
  · rename_i hn
    have z : t = 0 := le_antisymm (le_of_not_gt hn) r.2
    simp [z,income,service,busy,past]

/-- The upper bound follows from the most recent strictly positive arrival,
    even when the rest of the finite history adds nonpositive amounts. -/
theorem latest (A : Stream Ω) (d : GInput (panel Ω)) (f g : H Ω → ℝ)
    (hg : ∀ j, g j = 0 ∨ g j = 1) (j : H Ω) :
    tape (realize A d) f g j ≤ 0 ∨ ∃ i, 0 < f i ∧
      tape (realize A d) f g j ≤ tape (realize A d) f g i + f i := by
  let w := j.1
  let t : ℝ := j.2
  let k := fun u => g (pt w u)
  let F := fun u => f (pt w u)
  let s := past A w t
  let positive := s.filter fun i => 0 < F i
  by_cases yes : positive.Nonempty
  · let u := positive.max' yes
    obtain ⟨hu,fu⟩ := Finset.mem_filter.mp (positive.max'_mem yes)
    obtain ⟨_,hu0,hut⟩ := (member A w t u).mp hu
    let front := insert u (past A w u)
    have sub : front ⊆ s := by
      intro v hv
      rcases Finset.mem_insert.mp hv with e|h
      · exact e.symm ▸ hu
      obtain ⟨a,b,c⟩ := (member A w u v).mp h
      exact (member A w t v).mpr ⟨a,b,c.trans hut⟩
    have rem : (∑ i in s \ front, F i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
      by_contra! hpos
      have le : i ≤ u := Finset.le_max' positive _ (Finset.mem_filter.mpr ⟨hi,hpos⟩)
      apply hn
      rcases le.eq_or_lt with e|e
      · exact Finset.mem_insert.mpr (Or.inl e)
      have mem := (member A w t i).mp hi
      exact Finset.mem_insert.mpr (Or.inr ((member A w u i).mpr ⟨mem.1,mem.2.1,e⟩))
    have bound : (∑ i in s, F i) ≤ (∑ i in past A w u, F i) + F u := by
      have no : u ∉ past A w u := by simp [member]
      rw [← Finset.sum_sdiff sub, show front = insert u (past A w u) from rfl,
        Finset.sum_insert no]
      exact (add_le_of_nonpos_left rem).trans_eq (add_comm _ _)
    refine Or.inr ⟨pt w u,fu,?_⟩
    change (∑ i in s, F i) - service k t ≤
      (∑ i in past A w (u.toNNReal:ℝ), F i) - service k (u.toNNReal:ℝ) + F u
    rw [Real.coe_toNNReal u hu0]
    have drain := (increments k (fun _ => hg _) u t hu0 hut.le).1
    linarith only [bound,drain]
  · left
    have n : (∑ i in s, F i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      exact le_of_not_gt (fun h => yes ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩)
    exact sub_nonpos.mpr (n.trans ENNReal.toReal_nonneg)

/-- Primitive properties stated in Assumption 1 and the submitted utility
    and cost formulas. The threshold and both monotonicities are derived. -/
structure Business (d : GInput (panel Ω)) : Prop where
  data : valid d
  valueCap : 0 < d.usage d.cap
  usageContinuous : ContinuousOn d.usage (Icc 0 d.cap)
  marginalActual : ∀ t ∈ interior (Icc 0 d.cap), HasDerivAt d.usage (d.marginal t) t
  waitContinuous : ContinuousOn d.waitCost (Ici 0)
  positiveDerivative : ∀ t ∈ interior (Ici (0:ℝ)), 0 < deriv d.waitCost t
  unbounded : Tendsto d.waitCost atTop atTop

theorem rules (A : Stream Ω) (d : GInput (panel Ω)) (h : Business d) :
    Laws (realize A d) := by
  constructor
  · exact leftLimit A d
  · exact latest A d
  · obtain ⟨R,hR,hc⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (h.unbounded.eventually (eventually_ge_atTop (d.usage d.cap)))).exists
    have cont : ContinuousOn d.waitCost (Icc 0 R) := h.waitContinuous.mono (fun _ e => e.1)
    have lo : d.waitCost 0 ≤ d.usage d.cap := h.data.1.2.2.2.1.trans_le h.valueCap.le
    obtain ⟨L,hL,e⟩ := intermediate_value_Icc hR cont (show d.usage d.cap ∈
      Icc (d.waitCost 0) (d.waitCost R) from ⟨lo,hc⟩)
    refine ⟨L,lt_of_le_of_ne hL.1 ?_,e⟩
    intro eq
    exact h.valueCap.ne' (e.symm.trans ((congrArg d.waitCost eq.symm).trans h.data.1.2.2.2.1))
  · intro a b ha hab
    exact (strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ)) h.waitContinuous h.positiveDerivative)
      ha (ha.trans hab.le) hab
  · intro a ha hac
    have mono : MonotoneOn d.usage (Icc 0 d.cap) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.usageContinuous
      · exact fun t ht => (h.marginalActual t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(h.marginalActual t ht).deriv]
        exact (h.data.2.1 t (show t ∈ Icc 0 d.cap from interior_subset ht)).2.1
    exact mono ⟨ha,hac⟩ ⟨ha.trans hac,le_rfl⟩ hac
  · intro f g eq
    exact liminf_congr ((eventually_gt_atTop (0:ℝ)).mono eq)

structure Environment (Ω : Type) where
  stream : Stream Ω
  raw : GInput (panel Ω)

def interpret (Ω : Type) (m : ModelJudge.Model (GInput (panel Ω)) (GPlan (panel Ω)) ℝ) :
    ModelJudge.Model (Environment Ω) (GPlan (panel Ω)) ℝ where
  Raw := fun d => m.Raw (realize d.stream d.raw)
  accepts := fun d => Business d.raw
  feasible := fun d => m.feasible (realize d.stream d.raw)
  observe := fun d => m.observe (realize d.stream d.raw)
  value := fun d => m.value (realize d.stream d.raw)
  sense := m.sense

theorem price (d : GInput p) (h : Laws d) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  apply h.tail
  intro t ht; exact (if_pos ht).symm
end Waiting
open Waiting

theorem effective (Ω : Type) :
    PlanGraph.Equivalent (interpret Ω (gold (panel Ω))) (interpret Ω (submitted (panel Ω))) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have law := rules d.stream d.raw h
    exact ⟨x,(feas (realize d.stream d.raw) h.data law x).mp hx,rfl,(price _ law x).symm⟩
  · intro d h x hx
    have law := rules d.stream d.raw h
    exact ⟨x,(feas (realize d.stream d.raw) h.data law x).mpr hx,rfl,price _ law x⟩
end
#print axioms Waiting.leftLimit
#print axioms Waiting.latest
#print axioms Waiting.rules
#print axioms effective

#check effective

#check Waiting.leftLimit
#check Waiting.latest
#check Waiting.rules
#check effective
