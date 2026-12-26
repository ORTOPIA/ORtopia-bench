import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory
noncomputable section
namespace Search468
-- Two classes, two servers. lambda=(1,1), mu=(2,2), slack 1/4.
-- Bernoulli means 3/4,1/4,1/5,3/5 in row order.
def flow (a b c d : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a+b = 1 ∧ c+d = 1 ∧ a+c ≤ 7/4 ∧ b+d ≤ 7/4
def earn (a b c d : ℝ) := 3/4*a + 1/4*b + 1/5*c + 3/5*d

-- balance, comparison, optFlow: the static optimum.
theorem static : flow 1 0 0 1 ∧ earn 1 0 0 1 = 27/20 ∧
    ∀ a b c d, flow a b c d → earn a b c d ≤ 27/20 ∧
      (earn a b c d = 27/20 → a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  refine ⟨by norm_num [flow], by norm_num [earn],?_⟩
  rintro a b c d ⟨ha,hb,hc,hd,h1,h2,_,_⟩
  unfold earn
  exact ⟨by linarith,fun h => ⟨by linarith,by linarith,by linarith,by linarith⟩⟩

-- physical, once and departures: when both first service requirements exceed t,
-- neither server can have finished its first job, whatever the route or its start time.
def early (s₁ s₂ : ℝ) := if 1/16 < s₁ ∧ 1/16 < s₂ then (0:ℝ) else 1
theorem pointwise (n a b c d s₁ s₂ : ℝ)
    (nonneg : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) (once : a+b+c+d ≤ n)
    (left : 1/16 < s₁ → a+c = 0) (right : 1/16 < s₂ → b+d = 0) :
    earn a b c d ≤ (3/4)*(n*early s₁ s₂) := by
  obtain ⟨ha,hb,hc,hd⟩ := nonneg
  unfold early earn
  split
  · rename_i h
    linarith [left h.1,right h.2]
  · linarith

-- primitives and induced: n counts both arrival streams at t=1/16. The expected
-- product below uses independence of the first two service clocks from both arrivals.
theorem transient {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (n s₁ s₂ a b c d : Ω → ℝ)
    (h : ∀ w, 0 ≤ a w ∧ 0 ≤ b w ∧ 0 ≤ c w ∧ 0 ≤ d w)
    (once : ∀ w, a w+b w+c w+d w ≤ n w)
    (l : ∀ w, 1/16 < s₁ w → a w+c w = 0) (r : ∀ w, 1/16 < s₂ w → b w+d w = 0)
    (arrival : (∫ w, n w ∂P) = 2*(1/16))
    (survive : (∫ w, early (s₁ w) (s₂ w) ∂P) = 1-Real.exp (-4*(1/16)))
    (indep : (∫ w, n w * early (s₁ w) (s₂ w) ∂P) =
      (∫ w, n w ∂P) * (∫ w, early (s₁ w) (s₂ w) ∂P))
    (hi : Integrable (fun w => n w * early (s₁ w) (s₂ w)) P)
    (hg : Integrable (fun w => earn (a w) (b w) (c w) (d w)) P) :
    (∫ w, earn (a w) (b w) (c w) (d w) ∂P)/(1/16) ≤ 3/8 ∧ (3:ℝ)/8 < 27/20 := by
  have bound : ∀ w, earn (a w) (b w) (c w) (d w) ≤
      (3/4:ℝ) • (n w * early (s₁ w) (s₂ w)) :=
    fun w => pointwise _ _ _ _ _ _ _ (h w) (once w) (l w) (r w)
  have hv := integral_mono hg (hi.smul (3/4:ℝ)) bound
  change (∫ w, earn (a w) (b w) (c w) (d w) ∂P) ≤
      ∫ w, (3/4:ℝ) • (n w * early (s₁ w) (s₂ w)) ∂P at hv
  rw [integral_smul,smul_eq_mul,indep,arrival,survive] at hv
  exact ⟨by linarith [Real.add_one_le_exp (-4*(1/16))], by norm_num⟩

#print axioms static
#print axioms pointwise
#print axioms transient
end Search468

-- Start of r23 mathematical audit
namespace R23Routing
noncomputable section
open Filter
open scoped Topology BigOperators
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Flows (I J : Type) := I → J → ℝ
def admissible (a : I → ℝ) (b : J → ℝ) (x : Flows I J) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = a i) ∧ ∀ j, ∑ i, x i j ≤ b j
def benchmark (θ x : Flows I J) := ∑ i, ∑ j, θ i j*x i j
def regret (θ x : Flows I J) (m : ℝ → Flows I J) (s : ℝ) :=
  ∑ i, ∑ j, θ i j * (s*x i j-m s i j)
def dual (θ : Flows I J) (v : I → ℝ) (w : J → ℝ) :=
  (∀ j, 0 ≤ w j) ∧ (∀ i j, θ i j ≤ v i + w j)
def stable (a : I → ℝ) (m : ℝ → Flows I J) :=
  ∀ i, ∃ z : ℝ, 0 ≤ z ∧ Tendsto (fun t => t*a i - ∑ j, m t i j) atTop (𝓝 z)
def workload (b : J → ℝ) (m : ℝ → Flows I J) :=
  ∀ t : ℝ, 0 ≤ t → ∀ j, (∑ i, m t i j) ≤ t*b j
def rate (θ : Flows I J) (m : ℝ → Flows I J) (s : ℝ) := benchmark θ (m s)/s

theorem unpack (θ x : Flows I J) (m : ℝ → Flows I J) (s : ℝ) :
    regret θ x m s = s * benchmark θ x - benchmark θ (m s) := by
  simp only [regret,benchmark,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dualBound (a : I → ℝ) (b : J → ℝ) (θ x : Flows I J)
    (v : I → ℝ) (w : J → ℝ) (hf : admissible a b x) (hd : dual θ v w) :
    benchmark θ x ≤ (∑ i, v i*a i) + ∑ j, w j*b j := by
  calc
    _ ≤ ∑ i, ∑ j, (v i+w j)*x i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hd.2 i j) (hf.1 i j)
    _ = (∑ i, v i*a i) + ∑ j, ∑ i, w j*x i j := by
      simp only [add_mul,Finset.sum_add_distrib]
      congr 1
      · simp only [← Finset.mul_sum,hf.2.1]
      · exact Finset.sum_comm
    _ ≤ _ := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.2.2 j) (hd.1 j)

theorem limitFlow (a : I → ℝ) (b : J → ℝ) (m : ℝ → Flows I J)
    (θ x : Flows I J) (hn : ∀ t i j, 0 ≤ t → 0 ≤ m t i j)
    (st : stable a m) (cap : workload b m)
    (hl : ∀ i j, Tendsto (fun t => m t i j/t) atTop (𝓝 (x i j))) :
    admissible a b x ∧ Tendsto (rate θ m) atTop (𝓝 (benchmark θ x)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    apply ge_of_tendsto (hl i j)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (hn _ _ _ ht.le) ht.le
  · intro i
    obtain ⟨z,_,hz⟩ := st i
    have h : Tendsto (fun t => a i - ∑ j, m t i j/t) atTop (𝓝 (a i-∑ j, x i j)) :=
      tendsto_const_nhds.sub (tendsto_finset_sum _ (fun j _ => hl i j))
    have h' : Tendsto (fun t : ℝ => a i - ∑ j, m t i j/t) atTop (𝓝 0) := by
      apply (hz.div_atTop tendsto_id).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      dsimp only [id_eq]
      rw [sub_div,mul_comm t, mul_div_cancel_right₀ _ ht.ne',Finset.sum_div]
    exact (sub_eq_zero.mp (tendsto_nhds_unique h h')).symm
  · intro j
    have h : Tendsto (fun t => ∑ i, m t i j/t) atTop (𝓝 (∑ i, x i j)) :=
      tendsto_finset_sum _ (fun i _ => hl i j)
    apply le_of_tendsto h
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← Finset.sum_div,div_le_iff ht,mul_comm]
    exact cap t ht.le j
  · have h : Tendsto (fun t => ∑ i, ∑ j, θ i j*(m t i j/t)) atTop
        (𝓝 (benchmark θ x)) := tendsto_finset_sum _ (fun i _ =>
        tendsto_finset_sum _ (fun j _ => tendsto_const_nhds.mul (hl i j)))
    apply h.congr
    intro t
    simp only [rate,benchmark,Finset.sum_div,mul_div_assoc]
#print axioms unpack
#print axioms dualBound
#print axioms limitFlow
end
end R23Routing

namespace R23Routing
noncomputable section
open Filter MeasureTheory
open scoped Topology
variable {I J : Type} [Fintype I] [Fintype J]
-- No limit assumption on individual routes. Even if route rates oscillate,
-- every dual bound is an eventual upper bound up to any positive tolerance.
theorem asymptoticBound (a : I → ℝ) (b : J → ℝ) (m : ℝ → Flows I J)
    (θ : Flows I J) (v : I → ℝ) (w : J → ℝ)
    (hn : ∀ t i j, 0 ≤ t → 0 ≤ m t i j)
    (st : stable a m) (cap : workload b m) (hd : dual θ v w)
    (ε : ℝ) (he : 0<ε) :
    ∀ᶠ s in atTop, rate θ m s < (∑ i,v i*a i)+(∑ j,w j*b j)+ε := by
  let z := fun s : ℝ => fun i : I => (∑ j, m s i j)/s
  have lim (i : I) : Tendsto (fun t => z t i) atTop (𝓝 (a i)) := by
    obtain ⟨_,_,h⟩ := st i
    have r := (tendsto_const_nhds (x:=a i)).sub (h.div_atTop tendsto_id)
    rw [sub_zero] at r
    apply r.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp only [id_eq,z]
    rw [sub_div,mul_comm t,mul_div_cancel_right₀ _ ht.ne']
    ring
  have e : Tendsto (fun t => (∑ i, v i*z t i) + (∑ j,w j*b j)) atTop
      (𝓝 ((∑ i,v i*a i)+(∑ j,w j*b j))) := by
    exact (tendsto_finset_sum _ (fun i _ => tendsto_const_nhds.mul (lim i))).add tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0:ℝ),e.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with t ht ht'
  have feasible : admissible (z t) b (fun i j => m t i j/t) := by
    refine ⟨fun i j => div_nonneg (hn _ _ _ ht.le) ht.le,?_,?_⟩
    · intro i
      exact (Finset.sum_div _ _ _).symm
    · intro j
      rw [←Finset.sum_div,div_le_iff ht,mul_comm]
      exact cap t ht.le j
  have q := dualBound _ _ θ _ v w feasible hd
  have eq : rate θ m t = benchmark θ (fun i j => m t i j/t) := by
    simp only [rate,benchmark,Finset.sum_div,mul_div_assoc]
  exact eq.trans_lt (q.trans_lt ht')
-- Index completions by observed route and completion order. Include all
-- customers in service before the current stage who finish during it.
def reports (D : ℕ → ℕ) (Y : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0,0)
  | k+1 => let old := reports D Y k
           let n := D (k+1)-D k
           (old.1+n,old.2+∑ i ∈ Finset.range n, Y (old.1+i))
theorem byCompletion (D : ℕ → ℕ) (Y : ℕ → ℝ) (start : D 0=0)
    (mono : Monotone D) (k : ℕ) :
    reports D Y k = (D k,∑ i ∈ Finset.range (D k), Y i) := by
  induction k with
  | zero => simp [reports,start]
  | succ k ih =>
    simp only [reports,ih]
    have eq := Nat.add_sub_of_le (mono (Nat.le_succ k))
    have h := Finset.sum_range_add Y (D k) (D (k+1)-D k)
    rw [eq] at h
    rw [eq,h]
def actual {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ℝ → I → J → ℕ) (s : ℝ) : Flows I J :=
  fun i j => ∫ u, (D u s i j:ℝ) ∂P
theorem wholeReturn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ℝ → I → J → ℕ) (θ : Flows I J) (s : ℝ)
    (h : ∀ i j, Integrable (fun u => (D u s i j:ℝ)) P) :
    rate θ (actual P D) s =
      (∫ u, ∑ i, ∑ j, θ i j*(D u s i j:ℝ) ∂P)/s := by
  have hterm (i : I) (j : J) := (h i j).const_mul (θ i j)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hterm i j))]
  unfold rate benchmark actual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hterm i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact (integral_smul (θ i j) (fun u => (D u s i j:ℝ))).symm
#print axioms asymptoticBound
#print axioms byCompletion
#print axioms wholeReturn
end
end R23Routing

namespace ServiceGraph
open R23Routing MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
open Classical
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Customer (I : Type) := I × ℕ
structure Job (I : Type) where
  who : Customer I
  start : ℝ
abbrev Trace (I J : Type) := J → ℕ → Option (Job I)
structure World (I J : Type) where
  arrival : Customer I → ℝ
  count : I → ℝ → ℕ
  duration : J → ℕ → ℝ
  observed : I → J → ℕ → ℝ
  positive : ∀ j m, 0<duration j m
  ordinal : ∀ i n t, arrival (i,n) ≤ t ↔ n<count i t
  empty : ∀ i, count i 0=0
def endAt (a : World I J) (j : J) (m : ℕ) (u : Job I) :=
  u.start+a.duration j m
def once (x : Trace I J) :=
  ∀ j m k n u v, x j m=some u → x k n=some v → u.who=v.who → (j,m)=(k,n)
def busy (a : World I J) (x : Trace I J) (j : J) (m : ℕ) (t : ℝ) :=
  ∃ u, x j m=some u ∧ endAt a j m u≤t
def released (a : World I J) (x : Trace I J) :=
  ∀ j n u, x j n=some u → a.arrival u.who≤u.start
-- An absent job represents an infinite start and finish.
def consecutive (a : World I J) (x : Trace I J) :=
  ∀ j n u, x j (n+1)=some u → busy a x j n u.start
def disjointSlots (a : World I J) (x : Trace I J) :=
  ∀ j n u, x j n=some u → ∀ m<n, busy a x j m u.start
theorem noOverlap (a : World I J) (x : Trace I J) :
    consecutive a x ↔ disjointSlots a x := by
  constructor
  · intro c j n
    induction n with
    | zero => intro u h m lt; omega
    | succ n ih =>
      intro u hu m hm
      have e := c j n u hu
      by_cases eq : m=n
      · exact eq.symm ▸ e
      obtain ⟨v,hv,ev⟩ := e
      obtain ⟨z,hz,ez⟩ := ih v hv m (by omega)
      refine ⟨z,hz,?_⟩
      unfold endAt at ev
      linarith [a.positive j n]
  · intro h j n u hu
    exact h j _ u hu n (Nat.lt_succ_self n)
def waiting (a : World I J) (x : Trace I J) (t : ℝ) :=
  {c : Customer I | a.arrival c≤t ∧ ¬∃ j m u, x j m=some u ∧ u.who=c ∧ u.start≤t}
def finished (a : World I J) (x : Trace I J) (t : ℝ) (i : I) (j : J) :=
  {m : ℕ | ∃ u, x j m=some u ∧ u.who.1=i ∧ endAt a j m u≤t}
def delivered (a : World I J) (x : Trace I J) (t : ℝ) (i : I) (j : J) :=
  {n : ℕ | ∃ m u, x j m=some u ∧ u.who=(i,n) ∧ endAt a j m u≤t}
def ordinal (x : Trace I J) (j : J) (m : ℕ) :=
  match x j m with
  | none => 0
  | some u => u.who.2
theorem countExactly (a : World I J) (x : Trace I J) (h : once x) (t : ℝ) (i : I) (j : J) :
    (finished a x t i j).ncard = (delivered a x t i j).ncard := by
  have inj : Set.InjOn (ordinal x j) (finished a x t i j) := by
    rintro m ⟨u,hu,hui,_⟩ n ⟨v,hv,hvi,_⟩ e
    simp [ordinal,hu,hv] at e
    exact congrArg Prod.snd (h j m j n u v hu hv (Prod.ext (hui.trans hvi.symm) e))
  have eq : ordinal x j '' finished a x t i j = delivered a x t i j := by
    ext n
    constructor
    · rintro ⟨m,⟨u,hu,hi,he⟩,rfl⟩
      exact ⟨m,u,hu,Prod.ext hi (by simp [ordinal,hu]),he⟩
    · rintro ⟨m,u,hu,hi,he⟩
      exact ⟨m,⟨u,hu,by rw [hi],he⟩,by simp [ordinal,hu,hi]⟩
  rw [←eq,Set.ncard_image_of_injOn inj]
theorem completedBy (a : World I J) (x : Trace I J) (h : released a x) (t : ℝ) (i : I) (j : J) :
    delivered a x t i j ⊆ Set.Iio (a.count i t) := by
  rintro n ⟨m,u,hu,e,ht⟩
  apply (a.ordinal i n t).mp
  rw [←e]
  have hs := h j m u hu
  unfold endAt at ht
  linarith [a.positive j m]
theorem onlyOnce (a : World I J) (x : Trace I J) (h : once x)
    (t : ℝ) (i : I) {j k : J} (ne : j≠k) :
    Disjoint (delivered a x t i j) (delivered a x t i k) := by
  apply Set.disjoint_left.mpr
  rintro n ⟨m,u,hu,eu,_⟩ ⟨r,v,hv,ev,_⟩
  exact ne (congrArg Prod.fst (h j m k r u v hu hv (eu.trans ev.symm)))
#print axioms noOverlap
#print axioms countExactly
#print axioms completedBy
#print axioms onlyOnce
end
end ServiceGraph

namespace ServiceGraph
open R23Routing MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
open Classical
variable {I J : Type} [Fintype I] [Fintype J]
def started (x : Trace I J) (s : ℝ) :=
  {b : J × ℕ | ∃ u, x b.1 b.2 = some u ∧ u.start≤s}
theorem noExplosion (a : World I J) (x : Trace I J) (h : once x) (ha : released a x) (s : ℝ) :
    (started x s).Finite ∧ (started x s).ncard ≤ ∑ i,a.count i s := by
  let u := fun b : started x s => b.property.choose
  have job (b : started x s) : x b.val.1 b.val.2 = some (u b) ∧ (u b).start≤s :=
    b.property.choose_spec
  let A := Σ i : I, Fin (a.count i s)
  let f : started x s → A := fun b => ⟨(u b).who.1,(⟨(u b).who.2,
    (a.ordinal _ _ s).mp ((ha _ _ _ (job b).1).trans (job b).2)⟩)⟩
  have inject : Function.Injective f := by
    intro b c e
    have eq : (u b).who=(u c).who := congrArg (fun d : A => (d.1,d.2.val)) e
    exact Subtype.ext (h _ _ _ _ _ _ (job b).1 (job c).1 eq)
  haveI : Finite (started x s) := Finite.of_injective f inject
  haveI := Fintype.ofFinite (started x s)
  have b := Fintype.card_le_of_injective f inject
  refine ⟨Set.toFinite _,?_⟩
  simpa [Set.ncard_eq_toFinset_card',A,Fintype.card_sigma] using b
theorem lineBudget (a : World I J) (x : Trace I J) (h : once x)
    (ha : released a x) (t : ℝ) (i : I) :
    (∑ j, (delivered a x t i j).ncard) ≤ a.count i t := by
  haveI : ∀ j, Finite (delivered a x t i j) := fun j =>
    ((Set.finite_Iio _).subset (completedBy a x ha t i j)).to_subtype
  letI : ∀ j, Fintype (delivered a x t i j) := fun j => Fintype.ofFinite _
  let A := Σ j, delivered a x t i j
  let f : A → Fin (a.count i t) := fun d => ⟨d.2.val,completedBy a x ha t i d.1 d.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨j,n⟩ ⟨k,m⟩ e
    have eq : n.val=m.val := congrArg Fin.val e
    have jk : j=k := by
      by_contra bad
      exact (Set.disjoint_left.mp (onlyOnce a x h t i bad)) n.property (eq.symm ▸ m.property)
    subst k
    rw [show n=m from Subtype.ext eq]
  have b := Fintype.card_le_of_injective f inj
  simpa [A,Fintype.card_sigma,Set.ncard_eq_toFinset_card'] using b
theorem emptyStart (a : World I J) (x : Trace I J) (ha : released a x) :
    started x 0=∅ ∧ waiting a x 0=∅ ∧ ∀ i j, delivered a x 0 i j=∅ := by
  have zero (c : Customer I) : ¬ a.arrival c ≤ 0 := by
    rw [a.ordinal c.1 c.2 0,a.empty]
    exact Nat.not_lt_zero _
  refine ⟨Set.eq_empty_of_forall_not_mem ?_,Set.eq_empty_of_forall_not_mem ?_,?_⟩
  · rintro b ⟨u,e,t⟩
    exact zero _ ((ha _ _ _ e).trans t)
  · exact fun c h => zero c h.1
  · intro i j
    apply Set.eq_empty_of_forall_not_mem
    intro n hn
    have b : n<a.count i 0 := completedBy a x ha 0 i j hn
    rw [a.empty] at b
    exact Nat.not_lt_zero _ b
#print axioms noExplosion
#print axioms lineBudget
#print axioms emptyStart
end
end ServiceGraph

namespace ServiceGraph
open R23Routing MeasureTheory Filter
open scoped Topology BigOperators
noncomputable section
open Classical
variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
abbrev Rule (Ω I J : Type) := Ω → Trace I J
def slotCount (A : Ω → World I J) (x : Rule Ω I J) (ω : Ω) (s : ℝ) (i : I) (j : J) :=
  (finished (A ω) (x ω) s i j).ncard
def clientCount (A : Ω → World I J) (x : Rule Ω I J) (ω : Ω) (s : ℝ) (i : I) (j : J) :=
  (delivered (A ω) (x ω) s i j).ncard
-- H is the predecision record at each physical time, on the joint
-- sample space. H may include prior routing draws, never the draw itself.
def startBy (x : Rule Ω I J) (j : J) (n : ℕ) (c : Customer I) (s : ℝ) :=
  {ω | ∃ u, x ω j n=some u ∧ u.who=c ∧ u.start≤s}
structure Observer (Ω : Type) where
  view : ℝ → MeasurableSpace Ω
def causal (H : Observer Ω) (x : Rule Ω I J) :=
  ∀ j n c s, 0≤s → @MeasurableSet Ω (H.view s) (startBy x j n c s)
def physical (a : World I J) (x : Trace I J) :=
  released a x ∧ once x ∧ disjointSlots a x
def rows (a : World I J) (x : Trace I J) :=
  released a x ∧ once x ∧ consecutive a x ∧
  waiting a x 0=∅ ∧ (∀ i j, (finished a x 0 i j).ncard=0) ∧
  (∀ s, (started x s).Finite ∧ (started x s).ncard≤∑ i,a.count i s) ∧
  (∀ s i, (∑ j,(finished a x s i j).ncard)≤a.count i s)
theorem traceRows (a : World I J) (x : Trace I J) : physical a x ↔ rows a x := by
  constructor
  · rintro ⟨ha,h,c⟩
    obtain ⟨_,w,z⟩ := emptyStart a x ha
    refine ⟨ha,h,(noOverlap _ _).mpr c,w,?_,noExplosion _ _ h ha,?_⟩
    · intro i j
      rw [countExactly _ _ h,z]
      simp
    · intro s i
      simp only [countExactly _ _ h]
      exact lineBudget a x h ha s i
  · rintro ⟨ha,h,c,_⟩
    exact ⟨ha,h,(noOverlap _ _).mp c⟩
def eligible (P : Measure Ω) (A : Ω → World I J) (H : Observer Ω)
    (a : I → ℝ) (b : J → ℝ) (x : Rule Ω I J) :=
  causal H x ∧ (∀ᵐ ω ∂P, physical (A ω) (x ω)) ∧
    stable a (actual P (clientCount A x)) ∧ workload b (actual P (clientCount A x))
def certificate (P : Measure Ω) (A : Ω → World I J) (H : Observer Ω)
    (a : I → ℝ) (b : J → ℝ) (x : Rule Ω I J) :=
  causal H x ∧ (∀ᵐ ω ∂P, rows (A ω) (x ω)) ∧
    stable a (actual P (slotCount A x)) ∧ workload b (actual P (slotCount A x))
theorem traceMeans (P : Measure Ω) (A : Ω → World I J) (x : Rule Ω I J)
    (h : ∀ᵐ ω ∂P, physical (A ω) (x ω)) :
    actual P (slotCount A x) = actual P (clientCount A x) := by
  funext t i j
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  exact congrArg Nat.cast (countExactly (A ω) (x ω) hω.2.1 t i j)
-- Subclasses F can constrain the same decisions by any stage rules,
-- or fix the same policy simultaneously for multiple parameter values.
theorem policyGraph (P : Measure Ω) (A : Ω → World I J)
    (H : Rule Ω I J → Observer Ω)
    (a : I → ℝ) (b : J → ℝ) (θ opt : Flows I J)
    (F : Set (Rule Ω I J)) (x : Rule Ω I J) (r R : ℝ → ℝ) :
    (x ∈ F ∧ eligible P A (H x) a b x ∧
      (∀ t, 0<t → rate θ (actual P (clientCount A x)) t=r t) ∧
      (∀ t, 0≤t → t*benchmark θ opt-benchmark θ (actual P (clientCount A x) t)=R t)) ↔
    (x ∈ F ∧ certificate P A (H x) a b x ∧
      (∀ t, 0<t → rate θ (actual P (slotCount A x)) t=r t) ∧
      (∀ t, 0≤t → regret θ opt (actual P (slotCount A x)) t=R t)) := by
  unfold eligible certificate
  simp only [←traceRows,unpack]
  by_cases h : ∀ᵐ ω ∂P, physical (A ω) (x ω)
  · rw [traceMeans P A x h]
  · simp [h]
#print axioms traceRows
#print axioms traceMeans
#print axioms policyGraph
end
end ServiceGraph

-- Private R24 check

namespace ServiceGraph
open R23Routing MeasureTheory
open scoped BigOperators ENNReal
open Classical
noncomputable section
variable {I J L Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
-- Time k is the start of episode k+1. The arrays use zero-based ordinals.
structure Episodes (Ω I J L : Type) where
  time : ℕ → ℝ
  initial : time 0=0
  growing : StrictMono time
  late : ∀ t, ∃ k, t < time k
  route : L → Flows I J
  action : Ω → ℕ → L
  draw : Ω → ℕ → Customer I → J
  beforeDraw : ℕ → Customer I → Observer Ω
  queues : Ω → ℝ → J → List (Customer I)
  after : Ω → ℝ → J → List (Customer I)
def pending (a : World I J) (x : Trace I J) (s : ℝ) (c : Customer I) :=
  a.arrival c≤s ∧ ¬∃ j n u, x j n=some u ∧ u.who=c ∧ u.start<s
def redraw (E : Episodes Ω I J L) (ω : Ω) (k : ℕ) :=
  0<k ∧ E.action ω k≠E.action ω (k-1)
def drawRequired (E : Episodes Ω I J L) (A : Ω → World I J) (x : Rule Ω I J)
    (k : ℕ) (c : Customer I) (ω : Ω) :=
  (E.time k<(A ω).arrival c ∧ (A ω).arrival c≤E.time (k+1)) ∨
    (redraw E ω k ∧ pending (A ω) (x ω) (E.time k) c)
def allocation (E : Episodes Ω I J L) (A : Ω → World I J) (x : Rule Ω I J)
    (ω : Ω) (c : Customer I) : ℕ → J
  | 0 => E.draw ω 0 c
  | k+1 => if drawRequired E A x (k+1) c ω then E.draw ω (k+1) c else allocation E A x ω c k
def routing (E : Episodes Ω I J L) (a : I → ℝ) (l : L) (i : I) (j : J) :=
  E.route l i j / a i
-- For every visible pre-draw record event, condition on the new action and
-- whether this draw is due. No independence between assignment and the past
-- is imposed outside the points where this conditional draw is required.
def assign (P : Measure Ω) (a : I → ℝ) (E : Episodes Ω I J L) (A : Ω → World I J) (x : Rule Ω I J) :=
  ∀ k c l j (B : Set Ω), @MeasurableSet _ ((E.beforeDraw k c).view (E.time k)) B →
    let event := {ω | ω ∈ B ∧ E.action ω k=l ∧ drawRequired E A x k c ω}
    (P {ω | ω ∈ event ∧ E.draw ω k c=j}).toReal =
      (P event).toReal * routing E a l c.1 j
def queueOrder (E : Episodes Ω I J L) (A : Ω → World I J) (x : Rule Ω I J)
    (ω : Ω) (s : ℝ) (j : J) :=
  (E.queues ω s j).Nodup ∧
  (E.queues ω s j).Pairwise (fun c h => (A ω).arrival c≤(A ω).arrival h) ∧
  (∀ k, E.time k≤s → s<E.time (k+1) → ∀ c, c∈E.queues ω s j ↔
     pending (A ω) (x ω) s c ∧ allocation E A x ω c k=j) ∧
  E.after ω s j = (E.queues ω s j).filter (fun c => decide (¬∃ n u,
    x ω j n=some u ∧ u.start=s ∧ u.who=c))
def available (a : World I J) (x : Trace I J) (j : J) (m : ℕ) (s : ℝ) :=
  (m=0 ∨ busy a x j (m-1) s) ∧ ∀ u, x j m=some u → s≤u.start
def nowServing (x : Trace I J) (j : J) (m : ℕ) (s : ℝ) (c : Customer I) :=
  ∃ u, x j m=some u ∧ u.start=s ∧ u.who=c
def fcfs (a : World I J) (x : Trace I J) (q : List (Customer I)) (j : J) (m : ℕ) (s : ℝ) :=
  (∀ c, available a x j m s → q.head?=some c → nowServing x j m s c) ∧
  ∀ c, nowServing x j m s c → q.head?=some c
def dispatchHead (a : World I J) (x : Trace I J) (q : List (Customer I)) (j : J) (m : ℕ) (s : ℝ) :=
  ∀ c, nowServing x j m s c ↔ available a x j m s ∧ q.head?=some c
theorem immediate (a : World I J) (x : Trace I J) (q : List (Customer I)) (j : J)
    (m : ℕ) (s : ℝ) (h : physical a x) :
    fcfs a x q j m s ↔ dispatchHead a x q j m s := by
  constructor
  · rintro ⟨serve,first⟩ c
    refine ⟨fun z => ⟨?_,first c z⟩,fun z => serve c z.1 z.2⟩
    obtain ⟨u,e,rfl,_⟩ := z
    refine ⟨?_,?_⟩
    · rcases Nat.eq_zero_or_pos m with eq|pos
      · exact Or.inl eq
      · exact Or.inr (h.2.2 j m u e (m-1) (by omega))
    · intro v ev
      rw [Option.some.inj (e.symm.trans ev)]
  · intro rule
    exact ⟨fun c ready head => (rule c).mpr ⟨ready,head⟩,fun c serving => ((rule c).mp serving).2⟩
-- Reward tape entries are indexed by the order of actual completion.
def indexAt (k : ℕ) (count : ℕ) (pay : ℕ → ℝ) : ℝ≥0∞ :=
  if count=0 then ⊤ else ENNReal.ofReal
    ((∑ n ∈ Finset.range count, pay n)/count+Real.sqrt (Real.log k/count))
def confidence (E : Episodes Ω I J L) (a : World I J) (D : ℝ → I → J → ℕ) (k : ℕ) (l : L) :=
  ∑ i, ∑ j, if 0<E.route l i j then ENNReal.ofReal (E.route l i j) *
    indexAt k (D (E.time k) i j) (a.observed i j) else 0
def choose (E : Episodes Ω I J L) (a : World I J) (D : ℝ → I → J → ℕ) (ω : Ω) :=
  ∀ k l, confidence E a D k l ≤ confidence E a D k (E.action ω k)
def useStage (E : Episodes Ω I J L) (H : Observer Ω) :=
  ∀ k l, @MeasurableSet _ (H.view (E.time k)) {ω | E.action ω k=l}
def operation (P : Measure Ω) (E : Episodes Ω I J L) (H : Observer Ω) (A : Ω → World I J)
    (a : I → ℝ) (x : Rule Ω I J) (slots : Bool) :=
  useStage E H ∧ assign P a E A x ∧ ∀ᵐ ω ∂P,
    choose E (A ω) (if slots then slotCount A x ω else clientCount A x ω) ω ∧
    ∀ s, 0≤s → ∀ j, queueOrder E A x ω s j ∧ ∀ m,
      (if slots then fcfs else dispatchHead) (A ω) (x ω) (E.queues ω s j) j m s
theorem identicalOperations (P : Measure Ω) (E : Episodes Ω I J L) (H : Observer Ω)
    (A : Ω → World I J) (a : I → ℝ) (x : Rule Ω I J)
    (legal : ∀ᵐ ω ∂P, physical (A ω) (x ω)) :
    operation P E H A a x false ↔ operation P E H A a x true := by
  unfold operation
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    filter_upwards [h,legal] with ω hω good
    have eq : slotCount A x ω = clientCount A x ω := by
      funext t i j
      exact countExactly _ _ good.2.1 _ _ _
    simpa only [Bool.false_eq_true,if_false,if_true,eq,immediate _ _ _ _ _ _ good] using hω
  · intro h
    filter_upwards [h,legal] with ω hω good
    have eq : slotCount A x ω = clientCount A x ω := by
      funext t i j
      exact countExactly _ _ good.2.1 _ _ _
    simpa only [Bool.false_eq_true,if_false,if_true,eq,immediate _ _ _ _ _ _ good] using hω
theorem adaptiveGraph (P : Measure Ω) (E : Episodes Ω I J L) (H : Rule Ω I J → Observer Ω)
    (A : Ω → World I J) (a : I → ℝ) (b : J → ℝ) (θ opt : Flows I J)
    (x : Rule Ω I J) (r R : ℝ → ℝ) :
    (operation P E (H x) A a x false ∧ eligible P A (H x) a b x ∧
      (∀ t, 0<t → rate θ (actual P (clientCount A x)) t=r t) ∧
      (∀ t, 0≤t → t*benchmark θ opt-benchmark θ (actual P (clientCount A x) t)=R t)) ↔
    (operation P E (H x) A a x true ∧ certificate P A (H x) a b x ∧
      (∀ t, 0<t → rate θ (actual P (slotCount A x)) t=r t) ∧
      (∀ t, 0≤t → regret θ opt (actual P (slotCount A x)) t=R t)) := by
  have g := policyGraph P A H a b θ opt {y | operation P E (H y) A a y false} x r R
  simp only [Set.mem_setOf_eq] at g
  rw [g]
  apply and_congr_left
  intro cert
  apply identicalOperations
  filter_upwards [cert.1.2.1] with ω h
  exact (traceRows _ _).mpr h
#print axioms immediate
#print axioms identicalOperations
#print axioms adaptiveGraph
end
end ServiceGraph


namespace ServiceGraph
open MeasureTheory R23Routing
noncomputable section
open Classical
variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
def rewardHistory (a : World I J) (D : ℝ → I → J → ℕ) (s : ℝ) :=
  fun (i : I) (j : J) (n : ℕ) => if n<D s i j then some (a.observed i j n) else none
def record (a : World I J) (x : Trace I J) (D : ℝ → I → J → ℕ) (s : ℝ) :=
  (fun t => if t≤s then some (fun i => a.count i t) else none,
    fun t => if t≤s then some (D t,rewardHistory a D t) else none,
    {z : J × ℕ × Customer I × ℝ | ∃ u, x z.1 z.2.1=some u ∧
       u.who=z.2.2.1 ∧ u.start=z.2.2.2 ∧ u.start<s})
theorem revealed (A : Ω → World I J) (x : Rule Ω I J) (ω : Ω)
    (h : physical (A ω) (x ω)) (s : ℝ) :
    record (A ω) (x ω) (slotCount A x ω) s=record (A ω) (x ω) (clientCount A x ω) s := by
  have eq : slotCount A x ω = clientCount A x ω := by
    funext t i j
    exact countExactly _ _ h.2.1 _ _ _
  rw [eq]
theorem ratio (μ : J → ℝ) (eps : ℝ) (D : ℝ → Flows I J)
    (pos : ∀ j, 0<μ j) (work : workload (fun j => μ j-eps) D) (t : ℝ) (ht : 0<t) (j : J) :
    (∑ i,D t i j)/(t*μ j) ≤ (μ j-eps)/μ j := by
  rw [div_le_div_iff (mul_pos ht (pos j)) (pos j)]
  calc
    _ ≤ (t*(μ j-eps))*μ j := mul_le_mul_of_nonneg_right (work t ht.le j) (pos j).le
    _ = _ := by ring
#print axioms revealed
#print axioms ratio
end
end ServiceGraph


namespace ServiceGraph
open R23Routing MeasureTheory
open scoped ENNReal
noncomputable section
variable {I J Ω Θ : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
-- Recover the UCB of the reference recursion, also for a currently unused
-- line whose last service had started before the episode.
def publishedIndex (k : ℕ) (state : ℕ × ℝ) : ℝ≥0∞ :=
  if state.1=0 then ⊤ else ENNReal.ofReal (state.2/state.1+Real.sqrt (Real.log k/state.1))
theorem eachIndex (D : ℕ → ℕ) (Y : ℕ → ℝ) (start : D 0=0)
    (mono : Monotone D) (k : ℕ) :
    publishedIndex k (reports D Y k) = indexAt k (D k) Y ∧
    publishedIndex 0 (reports D Y 0) = ⊤ := by
  rw [byCompletion D Y start mono k]
  exact ⟨rfl,by simp [publishedIndex,reports]⟩
-- Selection of the rule is outside the universal payoff parameter.
-- F may impose the same network, routing implementation and information
-- restrictions on that one rule, independently of the unknown mean.
theorem uniformRate (P : Θ → Measure Ω) (A : Θ → Ω → World I J)
    (H : Θ → Rule Ω I J → Observer Ω) (a : I → ℝ) (b : J → ℝ)
    (θ : Θ → Flows I J) (F : Set (Rule Ω I J)) (r : Θ → ℝ → ℝ) :
    (∃ x ∈ F, ∀ i, eligible (P i) (A i) (H i x) a b x ∧
       ∀ t : ℝ, 0<t → rate (θ i) (actual (P i) (clientCount (A i) x)) t = r i t) ↔
    (∃ x ∈ F, ∀ i, certificate (P i) (A i) (H i x) a b x ∧
       ∀ t : ℝ, 0<t → rate (θ i) (actual (P i) (slotCount (A i) x)) t = r i t) := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_⟩
    intro i
    obtain ⟨⟨hc,hp,hs,hw⟩,hv⟩ := h i
    have he := traceMeans (P i) (A i) x hp
    refine ⟨⟨hc,?_,by rw [he];exact hs,by rw [he];exact hw⟩,by rw [he];exact hv⟩
    filter_upwards [hp] with w good
    exact (traceRows _ _).mp good
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_⟩
    intro i
    obtain ⟨⟨hc,hr,hs,hw⟩,hv⟩ := h i
    have hp : ∀ᵐ w ∂P i, physical (A i w) (x w) := by
      filter_upwards [hr] with w good
      exact (traceRows _ _).mpr good
    have he := traceMeans (P i) (A i) x hp
    rw [he] at hs hw hv
    exact ⟨⟨hc,hp,hs,hw⟩,hv⟩
#print axioms eachIndex
#print axioms uniformRate
end
end ServiceGraph
