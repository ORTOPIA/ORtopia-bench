import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exponential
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
-- import Mathlib.Data.Fintype.Sigma
-- import Mathlib.Data.Fintype.BigOperators
-- import Mathlib.Analysis.SpecialFunctions.Exponential
namespace Clock
open LearningQueues Finset Filter
open scoped Topology
variable {p : GParam} {d : Input p}
-- Group paths by the number of exogenous arrivals by time t. At most n
-- service slots per server can be used. Even unused exponential durations
-- can be sampled independently of arrivals as in the original primitives.
-- Partition the conditional law separately for each slot, without assuming
-- the dispatch decision independent of its completion or of other slots.
structure Partition (d : Input p) (t : ℝ) where
  completed : (n : ℕ) → I p → Fin n → ℝ
  fastOther : (n : ℕ) → I p → Fin n → ℝ
  pay : (n : ℕ) → I p → Fin n → ℝ
  cmp : ∀ n j m, 0 ≤ completed n j m
  other : ∀ n j m, 0 ≤ fastOther n j m
  cdf : ∀ n j m, completed n j m + fastOther n j m = 1 - Real.exp (- (d.service j*t))
  bernoulli : ∀ n j m, 0 ≤ pay n j m ∧ pay n j m ≤ 1
def arrivals (d : Input p) := ∑ i,d.arrival i
def servers (d : Input p) := ∑ j,d.service j
def weight (z : ℝ) (n : ℕ) := Real.exp (-z) * (z^n / (n.factorial:ℝ))
def reward {t : ℝ} (q : Partition d t) (n : ℕ) :=
  ∑ j, ∑ m, q.completed n j m*q.pay n j m
def finite {t : ℝ} (q : Partition d t) :=
  (∑' n, weight (arrivals d*t) n*reward q n)/t
theorem moment (z : ℝ) : HasSum (fun n => weight z n*(n:ℝ)) z := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ z).mul_left (Real.exp (-z)*z)
  rw [← Real.exp_eq_exp_ℝ,mul_right_comm,Real.exp_neg,inv_mul_cancel (Real.exp_pos z).ne',one_mul] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one,sum_singleton,Nat.cast_zero,mul_zero,sub_zero]
  refine h.congr_fun ?_
  intro n
  simp only [weight,Real.exp_neg,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have pos : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp
  <;> ring
theorem serv (hd : dataOK d) (j : I p) : 0 < d.service j := by
  linarith [hd.2.2.1,(hd.2.2.2.1 j).1,(hd.2.2.2.1 j).2]
theorem bound (hd : dataOK d) {t : ℝ} (ht : 0<t) (q : Partition d t) :
    finite q ≤ arrivals d*servers d*t := by
  have a : 0 ≤ arrivals d := sum_nonneg (fun i _ => (hd.2.2.2.1 i).1.le)
  have nn n : 0 ≤ weight (arrivals d*t) n := by unfold weight; positivity
  have fst n : 0 ≤ reward q n := sum_nonneg (fun j _ => sum_nonneg
    fun m _ => mul_nonneg (q.cmp n j m) (q.bernoulli n j m).1)
  have est n : reward q n ≤ (n:ℝ)*(servers d*t) := by
    unfold reward servers
    rw [sum_mul,mul_sum]
    apply sum_le_sum;intro j _
    calc
      _ ≤ ∑ _ : Fin n, d.service j*t := by
        apply sum_le_sum; intro m _
        calc
          _ ≤ q.completed n j m := mul_le_of_le_one_right (q.cmp n j m) (q.bernoulli n j m).2
          _ ≤ _ := by linarith [q.other n j m, q.cdf n j m,Real.add_one_le_exp (-(d.service j*t))]
      _ = _ := by simp
  have major n : weight (arrivals d*t) n * reward q n ≤
      weight (arrivals d*t) n*(n:ℝ)*(servers d*t) := by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (est n) (nn n)
  have h := (moment (arrivals d*t)).mul_right (servers d*t)
  have sm := Summable.of_nonneg_of_le (fun n => mul_nonneg (nn n) (fst n)) major h.summable
  unfold finite
  apply (div_le_iff ht).mpr
  exact (tsum_le_tsum major sm h.summable).trans (by rw [h.tsum_eq];exact le_of_eq (by ring))
theorem separation (hd : dataOK d) {u : ℝ} (hu : 0<u) :
    ∃ t : ℝ, 0<t ∧ Nonempty (Partition d t) ∧ ∀ q : Partition d t, finite q < u := by
  let c := max (arrivals d*servers d) 0+1
  have hc : 0 < c := by dsimp only [c];positivity
  have ht := div_pos hu hc
  refine ⟨u/c,ht,⟨⟨fun _ _ _ => 0,fun _ j _ => 1-Real.exp (-(d.service j*(u/c))),
    fun _ _ _ => 0,fun _ _ _ => le_rfl,?_,fun _ _ _ => zero_add _,fun _ _ _ => ⟨le_rfl,zero_le_one⟩⟩⟩,?_⟩
  · intro n j m
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (serv hd j).le ht.le)))
  · intro q
    refine (bound hd ht q).trans_lt ?_
    have lower : arrivals d*servers d < c := by dsimp only [c];linarith [le_max_left (arrivals d*servers d) 0]
    exact (mul_lt_mul_of_pos_right lower ht).trans_eq (mul_div_cancel₀ _ hc.ne')
theorem positiveMean (hd : dataOK d) : ∃ i j, 0 < d.trueMean i j := by
  by_contra h
  have zero (i j : I p) : d.trueMean i j = 0 :=
    le_antisymm (le_of_not_gt (fun ht => h ⟨i,j,ht⟩)) (hd.2.2.2.2.1 i j).1
  have dual := hd.2.2.2.2.2.2.2.2.2.2.1
  let z := fun _ : I p => (0:ℝ)
  have c := dual z z (fun _ => le_rfl) (fun i j => by simp [z,zero]) (by
    intro f g e eq
    have ge : g=z := funext fun j => eq j rfl
    refine ⟨funext fun i => ?_,ge⟩
    have k := e i i (by simp [zero,z])
    simpa [ge,zero,z] using k)
  simp [z,zero,I] at c
  have h₂ := hd.1
  have l : 2*p.order ≤ p.order*p.order := Nat.mul_le_mul_right _ h₂
  omega
theorem route (hd : dataOK d) (i j : I p) :
    ∃ y : Flow p, validFlow d d.epsilon y ∧ 0 < y i j := by
  let a := min (d.arrival i) (d.service j - d.epsilon - d.arrival j)
  have ha : 0 < a := lt_min (hd.2.2.2.1 i).1 (by linarith [(hd.2.2.2.1 j).2])
  have hi : a ≤ d.arrival i := min_le_left _ _
  have hj : a ≤ d.service j-d.epsilon-d.arrival j := min_le_right _ _
  let y := fun r s : I p => (if r=s then d.arrival r else 0) +
    (if r=i then if s=j then a else 0 else 0) - (if r=i then if s=i then a else 0 else 0)
  refine ⟨y,⟨?_,?_,?_⟩,?_⟩
  · intro r s
    by_cases e : r=i
    · subst r
      by_cases l : s=i
      · subst s; simp only [y,if_true]; split_ifs <;> linarith
      · simp only [y,if_true,if_neg l,if_neg (Ne.symm l),sub_zero,zero_add]; split_ifs <;> linarith
    · simp [y,e]; split <;> linarith [(hd.2.2.2.1 r).1]
  · intro r
    by_cases e : r=i <;> simp [y,e,sum_add_distrib,sum_sub_distrib]
  · intro s
    simp only [y,sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
    have h := (hd.2.2.2.1 s).2
    by_cases e : s=j
    · subst s; simp only [if_true];split_ifs <;> linarith
    · simp only [if_neg e,add_zero];split_ifs <;> linarith
  · by_cases e : i=j
    · subst j;simpa [y] using (hd.2.2.2.1 i).1
    · simpa [y,e,Ne.symm e] using ha
theorem posOpt (hd : dataOK d) {x : Flow p} (h : (gold p).feasible d x) : 0 < rewardRate d x := by
  obtain ⟨i,j,e⟩ := positiveMean hd
  obtain ⟨y,v,k⟩ := route hd i j
  have z (a b : I p) : 0 ≤ d.trueMean a b*y a b := mul_nonneg (hd.2.2.2.2.1 a b).1 (v.1 a b)
  apply lt_of_lt_of_le _ (h.2.2.2 y v)
  unfold rewardRate
  apply lt_of_lt_of_le _ (single_le_sum (f:=fun a => ∑ b,d.trueMean a b*y a b)
    (fun a _ => sum_nonneg fun b _ => z a b) (mem_univ i))
  exact (mul_pos e k).trans_le (single_le_sum (f:=fun b => d.trueMean i b*y i b)
    (fun b _ => z i b) (mem_univ j))
theorem longRun {x : Flow p} (h : (gold p).feasible d x) :
    Tendsto (fun t : ℝ => (∑ i,∑ j,d.trueMean i j*departures d i j t)/t) atTop
      (𝓝 (rewardRate d x)) := by
  simp only [sum_div,mul_div_assoc]
  exact actualPayoffLimit h
end Clock
open Clock LearningQueues
theorem distinction {p : GParam} {d : Input p} {x : Flow p}
    (hd : (gold p).accepts d) (h : (gold p).feasible d x) :
    ∃ t : ℝ, 0<t ∧ Nonempty (Partition d t) ∧ ∀ q : Partition d t, finite q < rewardRate d x :=
  separation hd (posOpt hd h)

#print axioms Clock.moment
#print axioms Clock.bound
#print axioms Clock.separation
#print axioms Clock.longRun
#print axioms Clock.positiveMean
#print axioms Clock.route
#print axioms Clock.posOpt
#print axioms distinction
-- The finite-time policy problem in equation (1), as distinguished
-- from the public long-run LP target above. Both representations run on
-- the SAME arrival, service and observation space. All slots are physical
-- service slots, not adjustable expected departure rates.
namespace Physical
open MeasureTheory Finset Filter
open scoped Topology
variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
abbrev Job (I : Type) := I × ℕ
abbrev Slot (J : Type) := J × ℕ
structure Rule (I J Ω : Type) where
  assignment : Ω → Slot J → Option (Job I)
  start : Ω → Slot J → ℝ
structure Market (I J Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  arrivals : Ω → I → ℝ → ℕ
  service : Ω → Slot J → ℝ
  rate : I → ℝ
  speed : J → ℝ
  mean : I → J → ℝ
  margin : ℝ
  horizon : ℝ
  visible : Rule I J Ω → ℝ → MeasurableSpace Ω
-- These requirements use only the first moments of the Poisson arrivals,
-- so the proof is independent of the particular random-variable encoding.
def live (d : Market I J Ω) (w : Ω) := (∀ i, Monotone (d.arrivals w i)) ∧ ∀ u,0 ≤ d.service w u
def validInput (d : Market I J Ω) :=
  0 < d.horizon ∧ (∀ j,0 < d.speed j) ∧
  (∀ i t, 0 ≤ t → Measurable (fun w => d.arrivals w i t) ∧
    Integrable (fun w => (d.arrivals w i t:ℝ)) d.law ∧
    (∫ w,(d.arrivals w i t:ℝ) ∂d.law)=t*d.rate i) ∧
  (∀ u,Measurable (fun w => d.service w u)) ∧ ∀ᵐ w ∂d.law,live d w
def causal (d : Market I J Ω) (x : Rule I J Ω) :=
  (∀ u,Measurable (fun w => x.start w u)) ∧
  (∀ u a,MeasurableSet {w | x.assignment w u=some a}) ∧
  ∀ t u a,@MeasurableSet Ω (d.visible x t) {w | x.assignment w u=some a ∧ x.start w u ≤ t}
def finish (d : Market I J Ω) (x : Rule I J Ω) (w : Ω) (u : Slot J) :=
  x.start w u + d.service w u
def legal (d : Market I J Ω) (x : Rule I J Ω) (w : Ω) :=
  (∀ u a, x.assignment w u=some a → 0 ≤ x.start w u ∧
    a.2 < d.arrivals w a.1 (x.start w u) ∧
    ∀ k : ℕ,k<u.2 → ∃ b,x.assignment w (u.1,k)=some b ∧ finish d x w (u.1,k) ≤ x.start w u) ∧
  ∀ u v a,x.assignment w u=some a → x.assignment w v=some a → u=v
def done (d : Market I J Ω) (x : Rule I J Ω) (w : Ω) (t : ℝ) (u : Slot J) (a : Job I) :=
  x.assignment w u=some a ∧ finish d x w u ≤ t
def cap (d : Market I J Ω) (w : Ω) (t : ℝ) := ∑ i,d.arrivals w i t
variable {d : Market I J Ω} {x : Rule I J Ω} {w : Ω} {t : ℝ}
theorem available (u : Slot J) (a : Job I) (hw : live d w) (h : legal d x w)
    (m : done d x w t u a) : a.2 < d.arrivals w a.1 t := by
  have s : x.start w u ≤ t := (le_add_of_nonneg_right (hw.2 u)).trans m.2
  exact (h.1 u a m.1).2.1.trans_le (hw.1 a.1 s)
-- A completion in slot k implies k+1 distinct jobs have arrived. Derive a
-- finite bound for both indices instead of truncating the infinite process.
theorem within (u : Slot J) (a : Job I) (hw : live d w) (h : legal d x w)
    (m : done d x w t u a) : u.2 < cap d w t := by
  have every (k : Fin (u.2+1)) : ∃ b,done d x w t (u.1,k.val) b := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with e|e
    · obtain ⟨b,kb,le⟩ := (h.1 u a m.1).2.2 k.val e
      exact ⟨b,kb,le.trans ((le_add_of_nonneg_right (hw.2 u)).trans m.2)⟩
    · rw [e];exact ⟨a,m⟩
  choose b good using every
  let f : Fin (u.2+1) → (Σ i,Fin (d.arrivals w i t)) := fun k =>
    ⟨(b k).1,⟨(b k).2,available _ _ hw h (good k)⟩⟩
  let extract : (Σ i,Fin (d.arrivals w i t)) → Job I := fun r => (r.1,r.2.val)
  have inj : Function.Injective f := by
    intro k l e
    have eq : b k=b l := congrArg extract e
    have g := (good k).1
    rw [eq] at g
    exact Fin.ext (congrArg Prod.snd (h.2 _ _ _ g (good l).1))
  have sz := Fintype.card_le_of_injective f inj
  simpa only [Fintype.card_fin,Fintype.card_sigma,cap] using sz
def client (d : Market I J Ω) (x : Rule I J Ω) (w : Ω) (t : ℝ) (i : I) (j : J) :=
  ∑ n ∈ range (d.arrivals w i t),if ∃ k,done d x w t (j,k) (i,n) then (1:ℝ) else 0
def slots (d : Market I J Ω) (x : Rule I J Ω) (w : Ω) (t : ℝ) (i : I) (j : J) :=
  ∑ k ∈ range (cap d w t),∑ n ∈ range (d.arrivals w i t),
    if done d x w t (j,k) (i,n) then (1:ℝ) else 0
theorem count (hw : live d w) (h : legal d x w) (t : ℝ) (i : I) (j : J) :
    slots d x w t i j = client d x w t i j := by
  unfold slots client
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  split
  · next e =>
    obtain ⟨k,g⟩ := e
    rw [sum_eq_single k]
    · exact if_pos g
    · intro l _ ne
      exact if_neg (fun f => ne (congrArg Prod.snd (h.2 (j,l) (j,k) (i,n) f.1 g.1)))
    · exact fun bad => (bad (mem_range.mpr (within _ _ hw h g))).elim
  · next e => exact sum_eq_zero fun k _ => if_neg fun f => e ⟨k,f⟩
theorem conservation (h : legal d x w) (t : ℝ) (i : I) :
    (∑ j,client d x w t i j) ≤ d.arrivals w i t := by
  unfold client
  rw [sum_comm]
  calc
    _ ≤ ∑ _n ∈ range (d.arrivals w i t),(1:ℝ) := by
      apply sum_le_sum
      intro n _
      by_cases e : ∃ j k, done d x w t (j,k) (i,n)
      · obtain ⟨j,k,g⟩ := e
        rw [sum_eq_single j]
        · exact le_of_eq (if_pos ⟨k,g⟩)
        · intro s _ ne
          apply if_neg
          rintro ⟨l,f⟩
          exact ne (congrArg Prod.fst (h.2 _ _ _ f.1 g.1))
        · simp
      · rw [sum_eq_zero (fun j _ => if_neg (fun f => e ⟨j,f⟩))]
        exact zero_le_one
    _ = _ := by simp
theorem randomIndex {N : Ω → ℕ} (m : Measurable N) (f : ℕ → Ω → ℝ)
    (g : ∀ n,Measurable (f n)) : Measurable (fun w => f (N w) w) := by
  intro s hs
  have e : (fun w => f (N w) w) ⁻¹' s = ⋃ n : ℕ,N ⁻¹' {n} ∩ f n ⁻¹' s := by
    ext w;simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (m (measurableSet_singleton n)).inter (g n hs)
theorem measurableCount (hd : validInput d) (c : causal d x) (ht : 0≤t) (i : I) (j : J) :
    Measurable (fun w => client d x w t i j) := by
  let f := fun n w => if ∃ k,done d x w t (j,k) (i,n) then (1:ℝ) else 0
  have m (n : ℕ) : Measurable (f n) := by
    have e : MeasurableSet {w | ∃ k,done d x w t (j,k) (i,n)} := by
      rw [Set.setOf_exists]
      apply MeasurableSet.iUnion
      intro k
      exact (c.2.1 (j,k) (i,n)).inter (measurableSet_le
        ((c.1 (j,k)).add (hd.2.2.2.1 (j,k))) measurable_const)
    exact Measurable.ite e measurable_const measurable_const
  exact randomIndex (hd.2.2.1 i t ht).1 (fun n w => ∑ a ∈ range n, f a w)
    (fun n => Finset.measurable_sum _ fun a _ => m a)
def physical (d : Market I J Ω) (x : Rule I J Ω) :=
  causal d x ∧ ∀ᵐ w ∂d.law,legal d x w
theorem integrable (hd : validInput d) (h : physical d x) (ht : 0≤t) (i : I) (j : J) :
    Integrable (fun w => client d x w t i j) d.law := by
  apply (hd.2.2.1 i t ht).2.1.mono' (measurableCount hd h.1 ht i j).aestronglyMeasurable
  filter_upwards [h.2] with w good
  have nn (b : J) : 0 ≤ client d x w t i b := sum_nonneg fun _ _ => by split <;> norm_num
  rw [Real.norm_eq_abs,abs_of_nonneg (nn j)]
  exact (single_le_sum (f:=client d x w t i) (fun b _ => nn b) (mem_univ j)).trans (conservation good t i)
def meanClient (d : Market I J Ω) (x : Rule I J Ω) (t : ℝ) (i : I) (j : J) :=
  ∫ w,client d x w t i j ∂d.law
def meanSlots (d : Market I J Ω) (x : Rule I J Ω) (t : ℝ) (i : I) (j : J) :=
  ∫ w,slots d x w t i j ∂d.law
theorem meanEq (hd : validInput d) (h : physical d x) : meanSlots d x = meanClient d x := by
  funext t i j
  apply integral_congr_ae
  filter_upwards [hd.2.2.2.2,h.2] with w hw good
  exact count hw good t i j
theorem population (hd : validInput d) (h : physical d x) (ht : 0≤t) (i : I) :
    0 ≤ t*d.rate i-∑ j,meanClient d x t i j := by
  apply sub_nonneg.mpr
  have g := hd.2.2.1 i t ht
  let f := fun j w => client d x w t i j
  have good (j) (_ : j ∈ univ) : Integrable (f j) d.law := integrable hd h ht i j
  unfold meanClient
  rw [← g.2.2,← integral_finset_sum univ good]
  apply integral_mono_ae (integrable_finset_sum univ good) g.2.1
  filter_upwards [h.2] with w ok
  exact conservation ok t i
def stable (d : Market I J Ω) (x : Rule I J Ω) :=
  ∀ i,∃ v : ℝ,Tendsto (fun t => t*d.rate i-∑ j,meanClient d x t i j) atTop (𝓝 v)
def positiveStable (d : Market I J Ω) (x : Rule I J Ω) :=
  ∀ i,∃ v : ℝ,0≤v ∧ Tendsto (fun t => t*d.rate i-∑ j,meanSlots d x t i j) atTop (𝓝 v)
theorem limits (hd : validInput d) (h : physical d x) : stable d x ↔ positiveStable d x := by
  unfold stable positiveStable
  rw [meanEq hd h]
  constructor
  · intro g i
    obtain ⟨v,hv⟩ := g i
    exact ⟨v,ge_of_tendsto hv ((eventually_ge_atTop (0:ℝ)).mono fun t ht => population hd h ht i),hv⟩
  · intro g i
    obtain ⟨v,_,hv⟩ := g i
    exact ⟨v,hv⟩
def workload (d : Market I J Ω) (x : Rule I J Ω) :=
  ∀ j t,0≤t → 0 ≤ t*(d.speed j-d.margin)-∑ i,meanClient d x t i j
def useRate (d : Market I J Ω) (x : Rule I J Ω) :=
  ∀ j t,0≤t → (∑ i,meanSlots d x t i j) ≤ t*(d.speed j-d.margin) ∧
    (0<t → (∑ i,meanSlots d x t i j)/(t*d.speed j) ≤ (d.speed j-d.margin)/d.speed j)
theorem utilization (hd : validInput d) (h : physical d x) : workload d x ↔ useRate d x := by
  unfold workload useRate
  rw [meanEq hd h]
  constructor
  · intro g j t ht
    have le := sub_nonneg.mp (g j t ht)
    refine ⟨le,fun pos => ?_⟩
    rw [div_le_div_iff (mul_pos pos (hd.2.1 j)) (hd.2.1 j)]
    exact (mul_le_mul_of_nonneg_right le (hd.2.1 j).le).trans (le_of_eq (by ring))
  · exact fun g j t ht => sub_nonneg.mpr (g j t ht).1
def referenceRate (d : Market I J Ω) (x : Rule I J Ω) :=
  (∫ w, ∑ i,∑ j,d.mean i j*client d x w d.horizon i j ∂d.law)/d.horizon
def submittedRate (d : Market I J Ω) (x : Rule I J Ω) :=
  (1/d.horizon)*(∑ i,∑ j,d.mean i j*meanSlots d x d.horizon i j)
theorem finiteRate (hd : validInput d) (h : physical d x) : referenceRate d x=submittedRate d x := by
  unfold referenceRate submittedRate
  rw [meanEq hd h,one_div,div_eq_inv_mul]
  congr 1
  let f := fun i j w => d.mean i j*client d x w d.horizon i j
  have ok (i : I) j (_ : j ∈ univ) : Integrable (f i j) d.law :=
    (integrable hd h hd.1.le i j).const_mul _
  rw [integral_finset_sum univ (f:=fun i w => ∑ j,f i j w)
    (fun i _ => integrable_finset_sum univ (ok i))]
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum univ (ok i)]
  exact sum_congr rfl fun j _ => integral_mul_left (d.mean i j) (fun w => client d x w d.horizon i j)
-- The two sides retain the same causal service policy. A common restriction
-- can select an episodic FCFS implementation without making any claim that
-- a particular heuristic is admissible or attains the LP optimum.
def paper (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (family : Market I J Ω → Rule I J Ω → Prop) :
    ModelJudge.Model (Market I J Ω) (Rule I J Ω) ℝ where
  Raw := fun _ => Rule I J Ω
  accepts := validInput
  feasible := fun d x => family d x ∧ physical d x ∧ stable d x ∧ workload d x
  observe := fun _ x => x
  value := referenceRate
  sense := .max
def original (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (family : Market I J Ω → Rule I J Ω → Prop) :
    ModelJudge.Model (Market I J Ω) (Rule I J Ω) ℝ where
  Raw := fun _ => Rule I J Ω
  accepts := validInput
  feasible := fun d x => family d x ∧ causal d x ∧ (∀ᵐ w ∂d.law,legal d x w) ∧
    positiveStable d x ∧ useRate d x
  observe := fun _ x => x
  value := submittedRate
  sense := .max
end Physical
open Physical
theorem sameFamily (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (family : Market I J Ω → Rule I J Ω → Prop) :
    PlanGraph.Equivalent (paper I J Ω family) (original I J Ω family) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d hd x ⟨g,h,s,b⟩
    exact ⟨x,⟨g,h.1,h.2,(limits hd h).mp s,(utilization hd h).mp b⟩,rfl,(finiteRate hd h).symm⟩
  · rintro d hd x ⟨g,c,l,s,b⟩
    have h : physical d x := ⟨c,l⟩
    exact ⟨x,⟨g,h,(limits hd h).mpr s,(utilization hd h).mpr b⟩,rfl,finiteRate hd h⟩
theorem effective (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω] :
    PlanGraph.Equivalent (paper I J Ω (fun _ _ => True)) (original I J Ω (fun _ _ => True)) :=
  sameFamily I J Ω _
end
#print axioms sameFamily
#print axioms Physical.available
#print axioms Physical.within
#print axioms Physical.count
#print axioms Physical.conservation
#print axioms Physical.measurableCount
#print axioms Physical.integrable
#print axioms Physical.population
#print axioms Physical.limits
#print axioms Physical.utilization
#print axioms Physical.finiteRate
#print axioms effective

#check Clock.moment
#check Clock.bound
#check Clock.separation
#check Clock.longRun
#check Clock.positiveMean
#check Clock.route
#check Clock.posOpt
#check distinction
#check sameFamily
#check Physical.available
#check Physical.within
#check Physical.count
#check Physical.conservation
#check Physical.measurableCount
#check Physical.integrable
#check Physical.population
#check Physical.limits
#check Physical.utilization
#check Physical.finiteRate
#check effective
