import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Live491
open ArrivalLearning MeasureTheory Set Classical
open scoped BigOperators Interval ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 5000
variable {p : Parameter} (d : Input p)
abbrev Price (p : Parameter) := PublishedPolicy p
abbrev Flow (p : Parameter) := Fin p.units → ℝ → ℝ → ℝ
abbrev StateValue := ℝ → Bool → ℝ≥0∞
abbrev Table (p : Parameter) := Fin (p.units+1) → StateValue
def atExposure (x : Price p) (i : Fin p.units) (v : ℝ) := if h : 0 ≤ v then x i ⟨v,h⟩ else 0
def rate := ∑ k, d.weight k * d.rate k
def shape := ∑ k, d.weight k * d.shape k

def bellman (x : Price p) (f : Flow p) (i : Fin p.units)
    (next : StateValue) (b : ℝ) (s : Bool) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, if t ≥ 0 then
    let u := f i b t
    let price := atExposure x i u
    ENNReal.ofReal (Real.exp (-d.discount*t) *
      ((((rate d+b)/(rate d+b+u-b)) ^ (shape d+i.val) * (shape d+i.val) /
       (rate d+b+u-b)) * Real.exp (-d.willingnessRate * max price 0))) *
      (ENNReal.ofReal (if s=true then price else -price) + next u s)
    else 0

def backward (x : Price p) (f : Flow p) : ℕ → ℕ → StateValue
  | 0,_ => fun _ _ => 0
  | k+1,n => if h : n < p.units then
      bellman d x f ⟨n,h⟩ (backward x f k (n+1)) else fun _ _ => 0

def table (x : Price p) (f : Flow p) : Table p := fun i => backward d x f (p.units-i.val) i.val

theorem row (x : Price p) (f : Flow p) (i : Fin p.units) :
    table d x f i.castSucc = bellman d x f i (table d x f i.succ) := by
  unfold table
  change backward d x f (p.units-i.val) i.val =
    bellman d x f i (backward d x f (p.units-(i.val+1)) (i.val+1))
  rw [show p.units-i.val = (p.units-(i.val+1))+1 by omega,backward,dif_pos i.isLt]

theorem last (x : Price p) (f : Flow p) :
    table d x f (Fin.last _) = fun _ _ => 0 := by
  simp [table,backward]

theorem increasing (r : Realization p) (h : admissible d r) (i : Fin p.units)
    (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : b ≤ r.exposure i b t := by
  rw [(h i).2.2.1 b t hb ht]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg ht (fun _ _ => (Real.exp_pos _).le)

def published (r : Realization p) : Price p := fun i v => r.price i v.val

theorem extend (r : Realization p) (h : (WholeReference.model p).feasible d r) :
    (submitted p).feasible d (published r,r.exposure,table d (published r) r.exposure) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact (h i).1.comp measurable_subtype_coe
  · intro i b hb
    simpa using (h i).2.2.1 b 0 hb le_rfl
  · rintro i b t ⟨ht,hb⟩
    refine ⟨?_,increasing d r h i b t hb ht⟩
    dsimp only
    rw [(h i).2.2.1 b t hb ht]
    rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    congr 2
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) t
    · rw [Set.indicator_of_mem hu,if_pos (show u ≥ 0 ∧ u ≤ t from hu)]
      rw [dif_pos (hb.trans (increasing d r h i b u hb hu.1))]
      rfl
    · rw [Set.indicator_of_not_mem hu,if_neg (show ¬ (u ≥ 0 ∧ u ≤ t) from hu)]
  · intro i b s _
    exact congrFun (congrFun (row d (published r) r.exposure i) b) s
  · intro b s
    exact congrFun (congrFun (last d (published r) r.exposure) b) s

theorem policyForward (r : (WholeReference.model p).Raw d)
    (hr : (WholeReference.model p).feasible d r) :
    ∃ x, (submitted p).feasible d x ∧
      (submitted p).observe d x = (WholeReference.model p).observe d r :=
  ⟨_,extend d r hr,rfl⟩

theorem recurrence (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (s : Bool)
    (hb : 0 ≤ b) : w i.castSucc b s = bellman d x f i (w i.succ) b s :=
  h.2.2.2.1 i b s hb

theorem unique (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w))
    (n : Nat) (i : Fin (p.units+1)) (hi : p.units-i.val = n)
    (b : ℝ) (s : Bool) (hb : 0 ≤ b) : w i b s = table d x f i b s := by
  induction n generalizing i b s with
  | zero =>
    have e : i = Fin.last p.units := Fin.ext (by rw [Fin.val_last];omega)
    rw [e,last]
    exact h.2.2.2.2 b s
  | succ n ih =>
    let j : Fin p.units := ⟨i.val,by omega⟩
    have e : i = j.castSucc := Fin.ext rfl
    rw [e,recurrence d x f w h j b s hb,row]
    unfold bellman
    congr 1
    funext t
    by_cases ht : t ≥ 0
    · rw [if_pos ht, if_pos ht]
      dsimp only
      rw [ih j.succ (by rw [Fin.val_succ]; dsimp [j];omega) _ _ (hb.trans (h.2.2.1 j b t ⟨ht,hb⟩).2)]
    · rw [if_neg ht,if_neg ht]

theorem average (g : Fin p.components → ℝ)
    (hg : ∀ i j, 0 < d.weight i → 0 < d.weight j → g i = g j)
    (i : Fin p.components) (hi : 0 < d.weight i) :
    (∑ k, d.weight k * g k) = g i := by
  calc
    _ = ∑ k, d.weight k * g i := by
      apply Finset.sum_congr rfl
      intro k _
      rcases (d.valid.2.2 k).2.2.eq_or_lt with hz|hp
      · rw [← hz,zero_mul,zero_mul]
      · rw [hg k i hp hi]
    _ = g i := by rw [← Finset.sum_mul,d.sumWeight,one_mul]

theorem homogeneous (i : Fin p.components) (hi : 0 < d.weight i) :
    rate d = d.rate i ∧ shape d = d.shape i :=
  ⟨average d d.rate (fun u v a b => (d.homogeneous u v a b).2) i hi,
   average d d.shape (fun u v a b => (d.homogeneous u v a b).1) i hi⟩


theorem active : ∃ i, 0 < d.weight i := by
  by_contra! h
  have e := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
  rw [d.sumWeight] at e
  norm_num at e

theorem denominators (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 < shape d + i.val ∧ 0 < rate d + b ∧ 0 < rate d + b + f i b t - b := by
  obtain ⟨j,hj⟩ := active d
  obtain ⟨hr,hs⟩ := homogeneous d j hj
  have hu : b ≤ f i b t := (h.2.2.1 i b t ⟨ht,hb⟩).2
  rw [hr,hs]
  exact ⟨add_pos_of_pos_of_nonneg (d.valid.2.2 j).1 (Nat.cast_nonneg _),
    add_pos_of_pos_of_nonneg (d.valid.2.2 j).2.1 hb,by linarith [(d.valid.2.2 j).2.1]⟩

def path (f : Flow p) (i : Fin p.units) (b t : ℝ) := f i b (max t 0)
def speed (x : Price p) (f : Flow p) (i : Fin p.units) (b t : ℝ) :=
  Real.exp (-d.willingnessRate * max (atExposure x i (path f i b t)) 0)

theorem equation (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) (t : ℝ) :
    path f i b t = b + ∫ u in (0:ℝ)..max t 0, speed d x f i b u := by
  have ht : 0 ≤ max t 0 := le_max_right _ _
  refine (h.2.2.1 i b (max t 0) ⟨ht,hb⟩).1.trans ?_
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  congr 2
  funext u
  by_cases hu : u ∈ Icc (0:ℝ) (max t 0)
  · rw [Set.indicator_of_mem hu,if_pos (show u ≥ 0 ∧ u ≤ max t 0 from hu)]
    simp only [speed,path,max_eq_left hu.1,atExposure]
  · rw [Set.indicator_of_not_mem hu,if_neg (show ¬ (u ≥ 0 ∧ u ≤ max t 0) from hu)]

-- Even before integrability is established, each strict upper level set
-- is order-connected. A failure of integrability on the largest interval
-- would force its endpoint value back to b.
theorem pathMeasurable (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) :
    Measurable (path f i b) := by
  apply measurable_of_Ioi
  intro c
  apply Set.OrdConnected.measurableSet
  constructor
  intro s hs t ht u hu
  change c < path f i b s at hs
  change c < path f i b t at ht
  change c < path f i b u
  by_cases hc : c < b
  · exact lt_of_lt_of_le hc (h.2.2.1 i b (max u 0) ⟨le_max_right _ _,hb⟩).2
  have hi : IntervalIntegrable (speed d x f i b) volume 0 (max t 0) := by
    by_contra hn
    rw [equation d x f w h i b hb t,intervalIntegral.integral_undef hn,add_zero] at ht
    contradiction
  have hi' : IntervalIntegrable (speed d x f i b) volume 0 (max u 0) := by
    apply hi.mono_set
    rw [uIcc_of_le (le_max_right _ _),uIcc_of_le (le_max_right _ _)]
    exact Icc_subset_Icc le_rfl (max_le_max hu.2 (le_refl (0:ℝ)))
  apply lt_of_lt_of_le hs
  rw [equation d x f w h i b hb s,equation d x f w h i b hb u]
  apply add_le_add_left
  refine intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) (le_max_right s 0)
    (max_le_max hu.1 (le_refl (0:ℝ))) ?_ hi'
  exact Filter.eventually_of_forall (fun _ => (Real.exp_pos _).le)

theorem realIntegral (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) (s t : ℝ) :
    IntervalIntegrable (speed d x f i b) volume s t := by
  have q : Measurable (atExposure x i) := by
    exact Measurable.dite (s:=Ici (0:ℝ)) (f:=x i) (g:=fun _ => 0) (h.1 i)
      measurable_const measurableSet_Ici
  have hs : Measurable (speed d x f i b) :=
    (measurable_const.mul ((q.comp (pathMeasurable d x f w h i b hb)).max measurable_const)).exp
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun hs.aestronglyMeasurable
  apply Filter.eventually_of_forall
  intro u
  change ‖speed d x f i b u‖ ≤ ‖(1:ℝ)‖
  unfold speed
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.valid.2.1.le) (le_max_right _ _))

theorem pathStrict (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (hb : 0 ≤ b) :
    StrictMonoOn (f i b) (Ici 0) := by
  intro s hs t ht hst
  have he (u : ℝ) (hu : 0 ≤ u) :
      f i b u = b + ∫ v in (0:ℝ)..u, speed d x f i b v := by
    simpa only [path,max_eq_left hu] using equation d x f w h i b hb u
  have hp : 0 < ∫ v in s..t, speed d x f i b v := by
    rw [intervalIntegral.integral_of_le hst.le]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).mp
      (realIntegral d x f w h i b hb s t)
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
    have hsupp : Function.support (speed d x f i b) = Set.univ :=
      Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne')
    change 0 < (volume.restrict (Ioc s t)) (Function.support (speed d x f i b))
    rw [hsupp,Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)
  rw [he s hs,he t ht,← intervalIntegral.integral_add_adjacent_intervals
    (realIntegral d x f w h i b hb 0 s) (realIntegral d x f w h i b hb s t)]
  exact add_lt_add_left (lt_add_of_pos_right _ hp) _

#print axioms policyForward
#print axioms unique
#print axioms homogeneous
#print axioms denominators
#print axioms pathMeasurable
#print axioms realIntegral
#print axioms pathStrict
end
end Live491
