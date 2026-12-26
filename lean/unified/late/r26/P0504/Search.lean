import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
open Set
noncomputable section
namespace Search504

-- Arbitrary sample path and job class. N=q+E, D=S(T), V is the service clock.
-- Only the following projections of queue_balance, queue_boundaries and
-- allocation_paths are used. The lemma needs no extra restriction on other classes.
structure Path where
  N : ℝ → ℕ
  D : ℝ → ℕ
  V : ℕ → ℝ
  T : ℝ → ℝ
  arrived : MonotoneOn N (Ici 0)
  count : ∀ t, 0 ≤ t → D t ≤ N t
  clock : StrictMono V
  v0 : V 0 = 0
  t0 : T 0 = 0
  smooth : ContinuousOn T (Ici 0)
  allocate : MonotoneOn T (Ici 0)
  lower : ∀ t, 0 ≤ t → V (D t) ≤ T t
  upper : ∀ t, 0 ≤ t → T t < V (D t+1)

variable (p : Path)
def fifo := ∀ t, 0 ≤ t → p.T t ≤ p.V (p.N t)
-- If empty at s, and no job has arrived by t after s, no head can be served.
def noPhantom := ∀ s t, 0 ≤ s → s ≤ t → p.D s = p.N s → p.N s = p.N t → p.T s = p.T t

theorem fifo_characterization : fifo p ↔ noPhantom p := by
  constructor
  · intro h s t hs hst hempty hsame
    have ht := hs.trans hst
    have lo := p.lower s hs
    rw [hempty,hsame] at lo
    exact le_antisymm (p.allocate hs ht hst) ((h t ht).trans lo)
  intro h t ht
  by_contra hbad
  have hgt := lt_of_not_ge hbad
  have hcont : ContinuousOn p.T (Icc 0 t) :=
    p.smooth.mono (fun _ hu => hu.1)
  have h0 : p.T 0 ≤ p.V (p.N t) := by
    rw [p.t0, ← p.v0]
    exact p.clock.monotone (Nat.zero_le _)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hcont ⟨h0,hgt.le⟩
  have hst := hs.2
  have hs0 := hs.1
  have hns := p.arrived hs0 ht hst
  have hds := p.count s hs0
  have hge : p.N t ≤ p.D s := by
    have hu := p.upper s hs0
    rw [he] at hu
    exact Nat.le_of_lt_succ (p.clock.lt_iff_lt.mp hu)
  have hn := h s t hs0 hst (by omega) (by omega)
  rw [← hn, he] at hgt
  exact lt_irrefl _ hgt

-- In particular one cannot buy any part of the first job before its arrival.
theorem before_first (h : noPhantom p) (t : ℝ) (ht : 0 ≤ t) (hn : p.N t = 0) :
    p.T t = 0 := by
  have hu := (fifo_characterization p).2 h t ht
  rw [hn, p.v0] at hu
  have hl := p.allocate (show (0:ℝ) ∈ Ici (0:ℝ) from le_refl (0:ℝ)) ht ht
  rw [p.t0] at hl
  exact le_antisymm hu hl

#print axioms fifo_characterization
#print axioms before_first
end Search504

namespace Search504.Network
open MeasureTheory Set
open scoped ENNReal BigOperators

structure Data (Ω : Type) [MeasurableSpace Ω] (I J : ℕ) where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  jobs : Fin I → Finset (Fin J)
  heavy : Set (Fin I)
  rate : Fin J → ℝ
  q : Ω → Fin J → ℕ
  u : Ω → Fin J → ℕ → ℝ
  v : Ω → Fin J → ℕ → ℝ
  h : Fin J → ℝ
  δ : ℝ
  r : ℝ
  valid : 0 < r ∧ 0 < δ ∧ ∀ j, 0 < rate j ∧ 0 < h j

variable {Ω : Type} [MeasurableSpace Ω] {I J : ℕ} (d : Data Ω I J)
abbrev Policy (Ω : Type) (J : ℕ) := Ω → Fin J → Path
variable (x : Policy Ω J)
def arrivalTime (w : Ω) (j : Fin J) (n : ℕ) :=
  ∑ k in Finset.range n, d.u w j (k+1) / d.rate j
def serviceTime (w : Ω) (j : Fin J) (n : ℕ) :=
  ∑ k in Finset.range n, d.v w j (k+1)
def renewal (time : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  IsGreatest {m | time m ≤ t} n

theorem exactDepartures (p : Path) {t : ℝ} (ht : 0 ≤ t) :
    renewal p.V (p.T t) (p.D t) := by
  refine ⟨p.lower t ht,?_⟩
  intro k hk
  have h : p.V k < p.V (p.D t + 1) := lt_of_le_of_lt hk (p.upper t ht)
  exact Nat.le_of_lt_succ (p.clock.lt_iff_lt.mp h)

def queue (w : Ω) (j : Fin J) (t : ℝ) := (x w j).N t - (x w j).D t
def linked (w : Ω) (j : Fin J) := (x w j).V = serviceTime d w j ∧
  queue x w j 0 = d.q w j ∧ ∀ t, 0 ≤ t →
    ∃ n, renewal (arrivalTime d w j) t n ∧ (x w j).N t = d.q w j + n
def information := ∀ j t, 0 ≤ t → Measurable (fun w => (x w j).T t)
def idle (w : Ω) (i : Fin I) (s : ℝ) := s - ∑ j in d.jobs i, (x w j).T s
def capacity (w : Ω) (i : Fin I) := ∀ s t, 0 ≤ s → s ≤ t →
  ∑ j in d.jobs i, ((x w j).T t - (x w j).T s) ≤ t - s
theorem capacityBridge (w : Ω) (i : Fin I) :
    capacity d x w i ↔ MonotoneOn (idle d x w i) (Ici 0) := by
  constructor
  · intro h s hs t _ hst
    have l := h s t hs hst
    rw [Finset.sum_sub_distrib] at l
    unfold idle
    linarith
  intro h s t hs hst
  have l := h (show s ∈ Ici (0:ℝ) from hs) (show t ∈ Ici (0:ℝ) from hs.trans hst) hst
  unfold idle at l
  rw [Finset.sum_sub_distrib]
  linarith
def nonidling (w : Ω) (i : Fin I) := i ∈ d.heavy → ∀ t, 0 ≤ t →
  idle d x w i t = ∫ s in Icc 0 t,
    if (∑ j in d.jobs i, queue x w j s) = 0 then (1:ℝ) else 0

def admissible (rule : Path → Prop) (cap : Ω → Fin I → Prop) :=
  information x ∧ ∀ w, (∀ j, linked d x w j ∧ rule (x w j) ∧
    ∀ t, 0 ≤ t → (x w j).T t ≤ t) ∧
  ∀ i, cap w i ∧ ContinuousOn (idle d x w i) (Ici 0) ∧
    idle d x w i 0 = 0 ∧ nonidling d x w i

def scaled (w : Ω) (j : Fin J) (t : ℝ) :=
  (queue x w j (d.r^2*t) : ℝ) / d.r^2
theorem scaleBridge (w : Ω) (j : Fin J) (t : ℝ) :
    d.r * scaled d x w j t = (queue x w j (d.r^2*t) : ℝ) / d.r := by
  have hn := ne_of_gt d.valid.1
  unfold scaled
  field_simp
  ring
def cost :=
  ∑ j, ENNReal.ofReal (d.h j) * ∫⁻ w, ∫⁻ t in Ici (0:ℝ),
    ENNReal.ofReal (Real.exp (-d.δ*t) * (d.r * scaled d x w j t)) ∂volume ∂d.P
def direct :=
  ∑ j, ENNReal.ofReal (d.h j) * ∫⁻ w, ∫⁻ t in Ici (0:ℝ),
    ENNReal.ofReal (Real.exp (-d.δ*t) * ((queue x w j (d.r^2*t) : ℝ) / d.r)) ∂volume ∂d.P

theorem optimizationBridge :
    sInf {v | ∃ y : Policy Ω J, admissible d y fifo (capacity d y) ∧ cost d y = v} =
    sInf {v | ∃ y : Policy Ω J, admissible d y noPhantom
      (fun w i => MonotoneOn (idle d y w i) (Ici 0)) ∧ direct d y = v} := by
  have hcap (y : Policy Ω J) : capacity d y =
      fun w i => MonotoneOn (idle d y w i) (Ici 0) := by
    funext w i
    exact propext (capacityBridge d y w i)
  have hf : fifo = noPhantom := funext fun p => propext (fifo_characterization p)
  have hc (y : Policy Ω J) : cost d y = direct d y := by
    simp only [cost,direct,scaleBridge]
  simp only [hf,hcap,hc]

#print axioms exactDepartures
#print axioms capacityBridge
#print axioms scaleBridge
#print axioms optimizationBridge
end Search504.Network

-- Start R24
namespace Search504.Network
open MeasureTheory Set
variable {Ω : Type} [MeasurableSpace Ω] {I J : ℕ} (d : Data Ω I J)
variable (x y : Policy Ω J)

def alloc (x : Policy Ω J) := fun w j (t : Set.Ici (0:ℝ)) => (x w j).T t
theorem single_queue (hx : ∀ w j, linked d x w j) (hy : ∀ w j, linked d y w j)
    (h : alloc x = alloc y) (w : Ω) (j : Fin J) (t : ℝ) (ht : 0 ≤ t) :
    (x w j).N t = (y w j).N t ∧ (x w j).D t = (y w j).D t ∧
    queue x w j t = queue y w j t := by
  have e : (x w j).T t = (y w j).T t := congrFun (congrFun (congrFun h w) j) ⟨t,ht⟩
  obtain ⟨a,ha,ea⟩ := (hx w j).2.2 t ht
  obtain ⟨b,hb,eb⟩ := (hy w j).2.2 t ht
  have ez := ha.unique hb
  have en := ea.trans ((congrArg (d.q w j + ·) ez).trans eb.symm)
  have u := exactDepartures (x w j) ht
  have v := exactDepartures (y w j) ht
  rw [e,(hx w j).1,←(hy w j).1] at u
  have ed := u.unique v
  exact ⟨en,ed,by rw [queue,queue,en,ed]⟩

theorem no_hidden_cost (hx : admissible d x fifo (capacity d x))
    (hy : admissible d y noPhantom (fun w i => MonotoneOn (idle d y w i) (Ici 0)))
    (h : alloc x = alloc y) : cost d x = direct d y := by
  have hc : cost d x = direct d x := by simp only [cost,direct,scaleBridge]
  rw [hc]
  unfold direct
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply lintegral_congr_ae
  filter_upwards with w
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))] with t ht
  rw [(single_queue d x y (fun v i => ((hx.2 v).1 i).1)
    (fun v i => ((hy.2 v).1 i).1) h w j _ (mul_nonneg (sq_nonneg _) ht)).2.2]

theorem all_allocations :
    {a | ∃ x : Policy Ω J, admissible d x fifo (capacity d x) ∧ (alloc x,cost d x) = a} =
    {a | ∃ x : Policy Ω J, admissible d x noPhantom
      (fun w i => MonotoneOn (idle d x w i) (Ici 0)) ∧ (alloc x,direct d x) = a} := by
  have hf : fifo = noPhantom := funext fun p => propext (fifo_characterization p)
  have hc (y : Policy Ω J) : capacity d y =
      fun w i => MonotoneOn (idle d y w i) (Ici 0) :=
    funext fun w => funext fun i => propext (capacityBridge d y w i)
  simp only [hf,hc,cost,direct,scaleBridge]
#print axioms single_queue
#print axioms no_hidden_cost
#print axioms all_allocations
end Search504.Network


namespace Search504.Network
open Filter Set MeasureTheory
-- Reference Assumption 3: the convergent scaled deviations for a heavy
-- resource imply exact unit nominal load. A divergence to -∞ implies ≤1.
theorem heavyLoad (x : ℕ → ℝ) (r θ : ℝ) (h : Tendsto x atTop (nhds r))
    (g : Tendsto (fun k : ℕ => (k:ℝ) * (x k-1)) atTop (nhds θ)) : r = 1 := by
  have hg := g.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu : Tendsto (fun k => x k - 1) atTop (nhds 0) := by
    apply hg.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    have hp : (k:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
    change (k:ℝ) * (x k-1) / k = x k - 1
    rw [mul_comm, mul_div_cancel_right₀ _ hp]
  exact sub_eq_zero.mp (tendsto_nhds_unique (h.sub_const 1) hu)
theorem lightLoad (x : ℕ → ℝ) (r : ℝ) (h : Tendsto x atTop (nhds r))
    (g : Tendsto (fun k : ℕ => (k:ℝ) * (x k-1)) atTop atBot) : r ≤ 1 := by
  by_contra hn
  obtain ⟨k,hk,hk'⟩ := ((h.eventually (Ioi_mem_nhds (lt_of_not_ge hn))).and
    (g.eventually (eventually_lt_atBot (0:ℝ)))).exists
  exact not_lt_of_ge (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (le_of_lt hk))) hk'
theorem nominal {J : ℕ} (s : Finset (Fin J)) (arrival : ℕ → Fin J → ℝ)
    (rate service : Fin J → ℝ) (h : ∀ j, Tendsto (fun k => arrival k j) atTop (nhds (rate j))) :
    Tendsto (fun k => ∑ j in s, arrival k j / service j) atTop
      (nhds (∑ j in s, rate j / service j)) :=
  tendsto_finset_sum _ (fun j _ => (h j).div_const _)
variable {Ω : Type} [MeasurableSpace Ω] {I J : ℕ} (d : Data Ω I J)
theorem noMixed :
    {j | ∃ i, j ∈ d.jobs i ∧ i ∈ d.heavy ∧ i ∈ d.heavyᶜ} = (∅ : Set (Fin J)) := by
  ext j
  exact ⟨fun ⟨_,_,hi,hl⟩ => (hl hi).elim,fun h => h.elim⟩
theorem allOptimizers (x : Policy Ω J) :
    (admissible d x fifo (capacity d x) ∧ ∀ y, admissible d y fifo (capacity d y) →
      cost d x ≤ cost d y) ↔
    (admissible d x noPhantom (fun w i => MonotoneOn (idle d x w i) (Ici 0)) ∧
      ∀ y, admissible d y noPhantom (fun w i => MonotoneOn (idle d y w i) (Ici 0)) →
        direct d x ≤ direct d y) := by
  have hf : fifo = noPhantom := funext fun p => propext (fifo_characterization p)
  have hc (y : Policy Ω J) : capacity d y =
      fun w i => MonotoneOn (idle d y w i) (Ici 0) :=
    funext fun w => funext fun i => propext (capacityBridge d y w i)
  simp only [hf,hc,cost,direct,scaleBridge]
#print axioms heavyLoad
#print axioms lightLoad
#print axioms nominal
#print axioms noMixed
#print axioms allOptimizers
end Search504.Network
