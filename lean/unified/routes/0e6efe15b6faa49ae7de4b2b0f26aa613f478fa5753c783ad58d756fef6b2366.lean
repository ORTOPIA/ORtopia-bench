import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Abel
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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
-- import Mathlib.MeasureTheory.Integral.Bochner
set_option maxHeartbeats 1800000
-- import Mathlib.Analysis.Complex.Basic
-- import Mathlib.Data.Real.Archimedean
-- import Mathlib.Data.Fintype.BigOperators
-- import Mathlib.Tactic.Linarith
-- import Mathlib.Tactic.Ring
namespace Grid
open scoped BigOperators

/-- All finite nondecreasing partitions of [0,1]. Only the first k+1
    values of u enter the sum. Any finite list can be extended constantly. -/
def partition (u : ℕ → ℝ) (k : ℕ) : Prop :=
  u 0 = 0 ∧ u k = 1 ∧ Monotone u

def chain (δ : ℝ → ℝ → ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i in Finset.range k, δ (u i) (u (i+1))

def lengths (δ : ℝ → ℝ → ℝ) : Set ℝ :=
  {z | ∃ (k : ℕ) (u : ℕ → ℝ), partition u k ∧ z = chain δ u k}

def length (δ : ℝ → ℝ → ℝ) : ℝ := sSup (lengths δ)

def grid (n i : ℕ) : ℝ := (i : ℝ) / (n.succ : ℝ)

theorem den (n : ℕ) : 0 < (n.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)

theorem uniform (n : ℕ) : partition (grid n) n.succ := by
  refine ⟨by simp [grid], div_self (den n).ne', ?_⟩
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (den n).le

theorem chainBound (δ : ℝ → ℝ → ℝ) (C : ℝ)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → δ s t ≤ C * (t - s)) :
    BddAbove (lengths δ) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨k,u,⟨hu0,huk,hum⟩,rfl⟩
  calc
    chain δ u k ≤ ∑ i in Finset.range k, C * (u (i+1) - u i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact lip _ _ (hu0 ▸ hum (Nat.zero_le i)) (hum (Nat.le_succ i))
        ((hum (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq huk)
    _ = C := by rw [← Finset.mul_sum, Finset.sum_range_sub u, huk, hu0, sub_zero, mul_one]

/-- Triangle inequality over any consecutive block of a polygon. -/
theorem block (δ : ℝ → ℝ → ℝ) (u : ℕ → ℝ)
    (tri : ∀ s t v, δ s v ≤ δ s t + δ t v)
    (i j : ℕ) (hij : i ≤ j) (hii : δ (u i) (u i) ≤ 0) :
    δ (u i) (u j) ≤ chain δ u j - chain δ u i := by
  induction j, hij using Nat.le_induction with
  | base => simpa only [sub_self] using hii
  | succ j _ ih =>
    have step : chain δ u (j+1) = chain δ u j + δ (u j) (u (j+1)) :=
      Finset.sum_range_succ _ _
    rw [step]
    linarith only [ih, tri (u i) (u j) (u (j+1))]

def idx (n : ℕ) (s : ℝ) : ℕ := ⌊s * (n.succ : ℝ)⌋₊

theorem snap (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ grid n (idx n s) ∧ grid n (idx n s) ≤ s ∧
    s - grid n (idx n s) ≤ 1 / (n.succ : ℝ) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (den n).le,
    (div_le_iff (den n)).mpr (Nat.floor_le (mul_nonneg hs (den n).le)), ?_⟩
  unfold grid
  rw [sub_le_iff_le_add, ← add_div, le_div_iff (den n), add_comm]
  exact (Nat.lt_floor_add_one _).le

/-- Rounding two partition points down to the mesh loses at most two
    mesh widths times the Lipschitz constant. -/
theorem stepBound (δ : ℝ → ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (sym : ∀ s t, δ s t = δ t s)
    (tri : ∀ s t v, δ s v ≤ δ s t + δ t v)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → δ s t ≤ C * (t - s))
    (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    δ s t ≤ (chain δ (grid n) (idx n t) - chain δ (grid n) (idx n s)) +
      (C * (1 / (n.succ : ℝ)) + C * (1 / (n.succ : ℝ))) := by
  obtain ⟨ha,has,ea⟩ := snap n s hs
  obtain ⟨hb,hbt,eb⟩ := snap n t (hs.trans hst)
  have ha1 := (has.trans hst).trans ht
  have hii := lip _ _ ha le_rfl ha1
  rw [sub_self,mul_zero] at hii
  have hab : idx n s ≤ idx n t := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (den n).le)
  have he := block δ (grid n) tri _ _ hab hii
  have ha' := (lip _ _ ha has (hst.trans ht)).trans (mul_le_mul_of_nonneg_left ea hc)
  have hb' := (lip _ _ hb hbt ht).trans (mul_le_mul_of_nonneg_left eb hc)
  rw [sym (grid n (idx n s)) s] at ha'
  linarith only [tri s (grid n (idx n s)) t,
    tri (grid n (idx n s)) (grid n (idx n t)) t, he, ha', hb']

theorem approximate (δ : ℝ → ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (sym : ∀ s t, δ s t = δ t s)
    (tri : ∀ s t v, δ s v ≤ δ s t + δ t v)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → δ s t ≤ C * (t - s))
    (k : ℕ) (u : ℕ → ℝ) (hu : partition u k) (n : ℕ) :
    chain δ u k ≤ chain δ (grid n) n.succ + ((k:ℝ) * (2*C)) / (n.succ : ℝ) := by
  obtain ⟨hu0,huk,hum⟩ := hu
  let p := fun i => chain δ (grid n) (idx n (u i))
  let e := C * (1 / (n.succ : ℝ))
  have h0 : p 0 = 0 := by simp [p,hu0,idx,chain]
  have hk : p k = chain δ (grid n) n.succ := by
    dsimp [p,idx]
    rw [huk,one_mul,Nat.floor_coe]
  calc
    chain δ u k ≤ ∑ i in Finset.range k, ((p (i+1) - p i) + (e+e)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact stepBound δ C hc sym tri lip n _ _ (hu0 ▸ hum (Nat.zero_le i)) (hum (Nat.le_succ i))
        ((hum (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_eq huk)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_sub p,hk,h0,sub_zero,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp only [e]
      ring

theorem equal (δ : ℝ → ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (_pos : ∀ s t, 0 ≤ δ s t)
    (sym : ∀ s t, δ s t = δ t s)
    (tri : ∀ s t v, δ s v ≤ δ s t + δ t v)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → δ s t ≤ C * (t - s)) :
    length δ = sSup (Set.range fun n : ℕ => ∑ i : Fin n.succ,
      δ ((i.val : ℝ) / (n.succ : ℝ)) ((i.val.succ : ℝ) / (n.succ : ℝ))) := by
  let L : Set ℝ := Set.range fun n : ℕ => ∑ i : Fin n.succ,
    δ ((i.val : ℝ) / (n.succ : ℝ)) ((i.val.succ : ℝ) / (n.succ : ℝ))
  have eq : ∀ n : ℕ, (∑ i : Fin n.succ, δ ((i.val : ℝ) / (n.succ : ℝ))
      ((i.val.succ : ℝ) / (n.succ : ℝ))) = chain δ (grid n) n.succ :=
    fun n => Fin.sum_univ_eq_sum_range (fun i => δ (grid n i) (grid n (i+1))) n.succ
  have sub : L ⊆ lengths δ := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n.succ,grid n,uniform n,eq n⟩
  have ne : L.Nonempty := ⟨_, 0, rfl⟩
  have bd := chainBound δ C lip
  refine le_antisymm (csSup_le (ne.mono sub) ?_) (csSup_le_csSup bd ne sub)
  rintro _ ⟨k,u,hu,rfl⟩
  change chain δ u k ≤ sSup L
  by_contra! h
  have hg : 0 < chain δ u k - sSup L := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (((k:ℝ) * (2*C)) / (chain δ u k - sSup L))
  have err : ((k:ℝ) * (2*C)) / (n.succ : ℝ) < chain δ u k - sSup L := by
    rw [div_lt_iff (den n),mul_comm (chain δ u k - sSup L)]
    exact (div_lt_iff hg).mp (hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
  have hl : chain δ (grid n) n.succ ≤ sSup L := le_csSup (bd.mono sub) ⟨n,eq n⟩
  linarith only [hl,err,approximate δ C hc sym tri lip k u hu n]

def distAt (x y : ℝ → ℝ) (a b s t : ℝ) : ℝ :=
  let dx := x (a + (b-a)*s) - x (a + (b-a)*t)
  let dy := y (a + (b-a)*s) - y (a + (b-a)*t)
  Real.sqrt (dx * dx + dy * dy)

theorem euclidean (x y : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ s t, 0 ≤ s → s ≤ t → (x t - x s)^2 + (y t - y s)^2 ≤ (t-s)^2) :
    length (distAt x y a b) = sSup (Set.range fun n : ℕ => ∑ i : Fin n.succ,
      distAt x y a b ((i.val : ℝ) / (n.succ : ℝ)) ((i.val.succ : ℝ) / (n.succ : ℝ))) := by
  let time := fun s => a + (b-a)*s
  let z : ℝ → ℂ := fun s => ⟨x (time s),y (time s)⟩
  have met : ∀ s t, distAt x y a b s t = dist (z s) (z t) := by
    intro s t
    rw [Complex.dist_eq_re_im,sq,sq]
    rfl
  have hc := sub_nonneg.mpr hab
  apply equal _ (b-a) hc
  · intro s t
    rw [met]
    exact dist_nonneg
  · intro s t
    rw [met, met, dist_comm]
  · intro s t v
    rw [met,met,met]
    exact dist_triangle _ _ _
  · intro s t hs hst _
    have ht : time s ≤ time t := add_le_add_left (mul_le_mul_of_nonneg_left hst hc) _
    have hs0 : 0 ≤ time s := add_nonneg ha (mul_nonneg hc hs)
    have hdiff : (b-a)*(t-s) = time t - time s := by dsimp only [time]; ring
    rw [met, dist_comm, Complex.dist_eq_re_im, Real.sqrt_le_iff, hdiff]
    exact ⟨sub_nonneg.mpr ht,h _ _ hs0 ht⟩

end Grid
-- import Mathlib.Analysis.Calculus.Deriv.Basic
-- import Mathlib.Analysis.SpecificLimits.Basic
-- import Mathlib.MeasureTheory.Function.Floor
-- import Mathlib.MeasureTheory.Integral.DominatedConvergence
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
-- import Mathlib.Tactic.Abel
namespace Grid
open Filter Topology MeasureTheory Set

abbrev unitTime := Set.Ico (0:ℝ) 1

def meshSpeed (z : ℝ → ℂ) (n i : ℕ) : ℝ :=
  dist (z (grid n i)) (z (grid n (i+1))) / (grid n (i+1) - grid n i)

def sampleSpeed (z : ℝ → ℂ) (n : ℕ) (t : ℝ) := meshSpeed z n (idx n t)

theorem width (n i : ℕ) : grid n (i+1) - grid n i = 1 / (n.succ:ℝ) := by
  unfold grid
  rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]

theorem strictGrid (n i : ℕ) : grid n i < grid n (i+1) := by
  rw [← sub_pos,width]
  exact one_div_pos.mpr (den n)

theorem inCell (n : ℕ) (t : ℝ) (ht : t ∈ unitTime) :
    grid n (idx n t) ≤ t ∧ t < grid n (idx n t + 1) ∧ grid n (idx n t + 1) ≤ 1 := by
  have hi : idx n t < n.succ := by
    apply (Nat.floor_lt (mul_nonneg ht.1 (den n).le)).mpr
    simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 (den n)
  refine ⟨(snap n t ht.1).2.1, ?_, ((uniform n).2.2 (Nat.succ_le_of_lt hi)).trans_eq
    (uniform n).2.1⟩
  unfold grid
  rw [lt_div_iff (den n),Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem speedConst (z : ℝ → ℂ) (n i : ℕ) :
    EqOn (sampleSpeed z n) (fun _ => meshSpeed z n i)
      (Ico (grid n i) (grid n (i+1))) := by
  intro t ht
  have lo : (i:ℝ) ≤ t * (n.succ:ℝ) := (div_le_iff (den n)).mp ht.1
  have hi : t * (n.succ:ℝ) < ((i+1 : ℕ):ℝ) := (lt_div_iff (den n)).mp ht.2
  rw [Nat.cast_add,Nat.cast_one] at hi
  have h : idx n t = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans lo)).mpr ⟨lo,hi⟩
  exact congrArg (meshSpeed z n) h

theorem sampleIntegral (z : ℝ → ℂ) (n : ℕ) :
    (∫ t in unitTime, sampleSpeed z n t) =
      chain (fun s t => dist (z s) (z t)) (grid n) n.succ := by
  have hi : ∀ i < n.succ, IntervalIntegrable (sampleSpeed z n) volume
      (grid n i) (grid n (i+1)) := by
    intro i _
    have hiCon :=  intervalIntegrable_iff_integrableOn_Ico_of_le
      (f := fun _ => meshSpeed z n i) (μ := volume) (strictGrid n i).le
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le (strictGrid n i).le).mpr
      ((hiCon.mp intervalIntegrable_const).congr_fun (speedConst z n i).symm measurableSet_Ico)
  have sum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [(uniform n).1,(uniform n).2.1,intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico] at sum
  refine sum.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  have le := (strictGrid n i).le
  rw [intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ico, setIntegral_congr measurableSet_Ico (speedConst z n i),
    ← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_const,smul_eq_mul,meshSpeed,
    mul_div_cancel₀ _ (sub_pos.mpr (strictGrid n i)).ne']

/-- A two-sided secant error is controlled by adding the errors from
    each endpoint to the point of differentiation. -/
theorem secant (z : ℝ → ℂ) (v : ℂ) (a t b ε : ℝ)
    (hat : a ≤ t) (htb : t < b)
    (ha : ‖z a - z t - (a - t) • v‖ ≤ ε * ‖a - t‖)
    (hb : ‖z b - z t - (b - t) • v‖ ≤ ε * ‖b - t‖) :
    dist (dist (z a) (z b) / (b-a)) ‖v‖ ≤ ε := by
  have hp := sub_pos.mpr (hat.trans_lt htb)
  have e : z b - z a - (b-a) • v =
      (z b - z t - (b-t) • v) - (z a - z t - (a-t) • v) := by
    simp only [sub_smul]
    abel
  have err := norm_sub_le (z b - z t - (b-t) • v) (z a - z t - (a-t) • v)
  rw [← e] at err
  have he := (abs_norm_sub_norm_le (z b - z a) ((b-a) • v)).trans err
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at he
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hat)] at ha
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr htb)] at hb
  have j : ‖z b - z a‖ / (b-a) - ‖v‖ =
      (‖z b - z a‖ - (b-a) * ‖v‖) / (b-a) := by
    rw [sub_div,mul_comm (b-a),mul_div_cancel_right₀ _ hp.ne']
  rw [Real.dist_eq,dist_comm (z a),dist_eq_norm,j,abs_div,abs_of_pos hp,div_le_iff hp]
  linarith only [he,ha,hb]

theorem sampleLimit (z : ℝ → ℂ) (v : ℂ) (t : ℝ) (ht : t ∈ unitTime)
    (hd : HasDerivAt z v t) :
    Tendsto (fun n => sampleSpeed z n t) atTop (𝓝 ‖v‖) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd).def (half_pos hε))
  have l : Tendsto (fun n : ℕ => 1 / (n.succ:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  filter_upwards [l.eventually (gt_mem_nhds hδ)] with n hn
  obtain ⟨ha,hb,_⟩ := inCell n t ht
  have hw := width n (idx n t)
  change 1 / (n.succ:ℝ) < δ at hn
  refine lt_of_le_of_lt (secant z v _ t _ (ε/2) ha hb (h ?_) (h ?_)) (half_lt_self hε)
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [hw,hn,hb]
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hb)]
    linarith only [hw,hn,ha]

theorem speedConverges (z v : ℝ → ℂ) (C : ℝ)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dist (z s) (z t) ≤ C * (t-s))
    (hv : ∀ᵐ t ∂volume.restrict unitTime, HasDerivAt z (v t) t) :
    Tendsto (fun n : ℕ => chain (fun s t => dist (z s) (z t)) (grid n) n.succ)
      atTop (𝓝 (∫ t in unitTime, ‖v t‖)) := by
  simp_rw [← sampleIntegral]
  have mt : ∀ᵐ t ∂volume.restrict unitTime, t ∈ unitTime := ae_restrict_mem measurableSet_Ico
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · intro n
    have m : Measurable (idx n) := (measurable_id.mul_const (n.succ:ℝ)).nat_floor
    exact ((measurable_of_countable (meshSpeed z n)).comp m).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [mt] with t ht
    have h := strictGrid n (idx n t)
    have le := lip _ _ (snap n t ht.1).1 h.le (inCell n t ht).2.2
    have pos := sub_pos.mpr h
    rw [Real.norm_eq_abs,sampleSpeed,meshSpeed,abs_of_nonneg (div_nonneg dist_nonneg pos.le)]
    exact (div_le_iff pos).mpr le
  · filter_upwards [hv,mt] with t hd ht
    exact sampleLimit z _ t ht hd

theorem speedLength (z v : ℝ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dist (z s) (z t) ≤ C * (t-s))
    (hv : ∀ᵐ t ∂volume.restrict unitTime, HasDerivAt z (v t) t) :
    length (fun s t => dist (z s) (z t)) = ∫ t in unitTime, ‖v t‖ := by
  let δ := fun s t => dist (z s) (z t)
  have lim := speedConverges z v C lip hv
  have bd := chainBound δ C lip
  have mem : ∀ n : ℕ, chain δ (grid n) n.succ ∈ lengths δ :=
    fun n => ⟨_,_,uniform n,rfl⟩
  apply le_antisymm
  · apply csSup_le ⟨_,mem 0⟩
    rintro _ ⟨k,u,hu,rfl⟩
    have err : Tendsto (fun n : ℕ => ((k:ℝ) * (2*C)) / (n.succ:ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
    have bound : ∀ n : ℕ, chain δ u k ≤ chain δ (grid n) n.succ + ((k:ℝ) * (2*C)) / (n.succ:ℝ) :=
      approximate δ C hc (fun s t => dist_comm _ _) (fun s t w => dist_triangle _ _ _) lip k u hu
    simpa only [add_zero] using ge_of_tendsto (lim.add err) (Filter.eventually_of_forall bound)
  · exact le_of_tendsto lim (Filter.eventually_of_forall (fun n => le_csSup bd (mem n)))
end Grid

#print axioms Grid.speedLength
-- import Mathlib.Analysis.BoundedVariation
-- import Mathlib.Analysis.Calculus.Deriv.Comp
-- import Mathlib.Analysis.Calculus.Deriv.Add
-- import Mathlib.Analysis.Calculus.Deriv.Mul
-- import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace Grid
open Filter Topology MeasureTheory Set

/-- A Lipschitz trajectory has a velocity almost everywhere. Changing to
    the unit time parameter preserves null sets for b>a. For b=a the
    reparametrized path is constant, with velocity zero everywhere. -/
theorem affineVelocity (z : ℝ → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : LipschitzOnWith 1 z (Ici 0)) :
    ∀ᵐ t ∂volume.restrict unitTime, HasDerivAt (fun u => z (a + (b-a)*u))
      ((b-a) • deriv z (a + (b-a)*t)) t := by
  rcases hab.eq_or_lt with h | h
  · subst b
    exact Filter.eventually_of_forall fun t => by
      simpa only [sub_self,zero_mul,add_zero,zero_smul] using
        (hasDerivAt_const t (z a))
  have hc := sub_pos.mpr h
  have nz : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by simp [ae_iff]
  have full : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ t → HasDerivAt z (deriv z t) t := by
    filter_upwards [hl.ae_differentiableWithinAt_of_mem_real,nz] with t ht hn ht0
    exact ((ht ht0).differentiableAt (Ici_mem_nhds (lt_of_le_of_ne ht0 (Ne.symm hn)))).hasDerivAt
  have changeTime : Measure.QuasiMeasurePreserving (fun t => a + (b-a)*t) volume volume :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hc.ne')
  have ft : ∀ᵐ t ∂volume.restrict unitTime, t ∈ unitTime := ae_restrict_mem measurableSet_Ico
  filter_upwards [ft,ae_restrict_of_ae (s := unitTime) (changeTime.ae full)] with t ht hd
  have dv := hd (add_nonneg ha (mul_nonneg hc.le ht.1))
  have dt : HasDerivAt (fun u : ℝ => a + (b-a)*u) (b-a) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (b-a)).const_add a)
  exact dv.scomp t dt

theorem timeIntegral (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    (∫ t in unitTime, (b-a) * f (a + (b-a)*t)) = ∫ t in Ico a b, f t := by
  unfold unitTime
  rw [← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_add_mul f (b-a) a,
    mul_zero,mul_one,add_zero,add_sub_cancel,intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico]

theorem travelTime (x y : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ s t, 0 ≤ s → s ≤ t → (x t - x s)^2 + (y t - y s)^2 ≤ (t-s)^2) :
    length (distAt x y a b) =
      ∫ t in Set.Ico a b, ‖deriv (fun u : ℝ => Complex.mk (x u) (y u)) t‖ := by
  let z : ℝ → ℂ := fun u => ⟨x u,y u⟩
  let time := fun t => a + (b-a)*t
  have bound : ∀ s t, 0 ≤ s → s ≤ t → dist (z s) (z t) ≤ t-s := by
    intro s t hs hst
    rw [dist_comm,Complex.dist_eq_re_im,Real.sqrt_le_iff]
    exact ⟨sub_nonneg.mpr hst,h s t hs hst⟩
  have hl : LipschitzOnWith 1 z (Ici 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact bound s t hs hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts),dist_comm]
      exact bound t s ht hts
  have hc := sub_nonneg.mpr hab
  have met : distAt x y a b = fun s t => dist (z (time s)) (z (time t)) := by
    funext s t
    rw [Complex.dist_eq_re_im,sq,sq]
    rfl
  have lip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      dist (z (time s)) (z (time t)) ≤ (b-a) * (t-s) := by
    intro s t hs hst _
    have su : 0 ≤ time s := add_nonneg ha (mul_nonneg hc hs)
    have st : time s ≤ time t := add_le_add_left (mul_le_mul_of_nonneg_left hst hc) _
    exact (bound _ _ su st).trans_eq (by dsimp only [time]; ring)
  rw [met, speedLength (fun t => z (time t)) (fun t => (b-a) • deriv z (time t))
    (b-a) hc lip (affineVelocity z a b ha hab hl)]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  exact timeIntegral (fun t => ‖deriv z t‖) a b hab
end Grid

#print axioms Grid.travelTime


open scoped BigOperators
namespace Repairman
variable {p : GParam}
structure Laws (d : GInput p) : Prop where
  mono : ∀ a b, d.almostSure a → (∀ w, a w → b w) → d.almostSure b
  meet : ∀ a b, d.almostSure a → d.almostSure b → d.almostSure (fun w => a w ∧ b w)
  unions : ∀ t (a : Nat → p.World → Prop), (∀ i, d.visibleEvent t (a i)) →
    d.visibleEvent t (fun w => ∃ i, a i w)
  complete : ∀ t a b, d.visibleEvent t a → d.almostSure (fun w => a w ↔ b w) → d.visibleEvent t b

def road (d : GInput p) (x : GPlan p) (w : p.World) (k : Nat) :=
  let a := x.startService w (x.order w k) + d.duration w (x.order w k)
  let b := x.startService w (x.order w k.succ)
  let t := fun (n i : Nat) => a + (b-a) * ((i : ℝ) / (n.succ : ℝ))
  let dx := fun n (i : Nat) => x.locX w (t n i) - x.locX w (t n i.succ)
  let dy := fun n (i : Nat) => x.locY w (t n i) - x.locY w (t n i.succ)
  sSup (Set.range fun n : Nat => ∑ i : Fin n.succ,
      Real.sqrt (dx n i.val * dx n i.val + dy n i.val * dy n i.val))

/-- The problem additionally assumes that mean driving time converges.
Taking all equal-mesh polygon lengths records distance actually travelled,
including detours. The length of a wait alone is zero. -/
def travel (d : GInput p) (x : GPlan p) :=
  d.converges (fun j => d.expect (fun w => sSup (Set.range (fun k : Nat =>
    if x.order w k.succ = j then road d x w k else 0))))

theorem metric (a b c e t s : ℝ) (le : s ≤ t) :
    Real.sqrt ((a-b)*(a-b)+(c-e)*(c-e)) ≤ t-s ↔
      (b-a)^2 + (e-c)^2 ≤ (t-s)^2 := by
  rw [Real.sqrt_le_iff]
  have z := sub_nonneg.mpr le
  have id : (a-b)*(a-b)+(c-e)*(c-e) = (b-a)^2 + (e-c)^2 := by ring
  simp only [id,z,true_and]

theorem feas (d : GInput p) (h : Laws d) (x : GPlan p) :
    ((gold p).feasible d x ∧ travel d x) ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨⟨speed,order,vis,jobs,path,cost⟩,drive⟩
    refine ⟨?_,?_,?_,?_,drive,cost⟩
    · intro t ht
      refine ⟨(vis t ht).1,(vis t ht).2.1,?_⟩
      intro i j
      simpa only [and_comm] using (vis t ht).2.2.2 i j
    · refine h.mono _ _ (h.meet _ _ speed path) ?_
      rintro w ⟨sp,pa⟩
      exact ⟨sp,fun t ht => ⟨(pa t ht).1,fun s hs =>
        (metric _ _ _ _ _ _ hs).mpr ((pa t ht).2 s hs)⟩⟩
    · refine h.mono _ _ (h.meet _ _ order jobs) ?_
      rintro w ⟨⟨sur,inj⟩,⟨a,b⟩⟩
      exact ⟨sur,inj,fun i => (a i).1,b⟩
    · exact h.mono _ _ jobs (fun _ hw j => (hw.1 j).2)
  · rintro ⟨vis,path,order,jobs,drive,cost⟩
    refine ⟨⟨h.mono _ _ path (fun _ hw => hw.1),
      h.mono _ _ order (fun _ hw => ⟨hw.1,hw.2.1⟩),?_,?_,?_,cost⟩,drive⟩
    · intro t ht
      obtain ⟨vx,vy,v⟩ := vis t ht
      refine ⟨vx,vy,?_,?_⟩
      · intro j
        apply h.complete t _ _ (h.unions t
          (fun i w => x.order w i = j ∧ x.startService w j ≤ t) (fun i => v i j))
        refine h.mono _ _ order ?_
        intro w hw
        obtain ⟨i,hi⟩ := hw.1 j
        exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨i,hi,e⟩⟩
      · intro i j
        simpa only [and_comm] using v i j
    · refine h.mono _ _ (h.meet _ _ order jobs) ?_
      rintro w ⟨ord,jo⟩
      exact ⟨fun i => ⟨ord.2.2.1 i,jo i⟩,ord.2.2.2⟩
    · refine h.mono _ _ path ?_
      intro w hw t ht
      exact ⟨(hw.2 t ht).1,fun s hs =>
        (metric _ _ _ _ _ _ hs).mp ((hw.2 t ht).2 s hs)⟩

open MeasureTheory Filter Topology
open scoped ENNReal

structure Physical (p : GParam) [MeasurableSpace p.World] where
  raw : GInput p
  law : Measure p.World
  prob : IsProbabilityMeasure law
  history : ℝ → MeasurableSpace p.World
  increasing : Monotone history

/-- A lossless wire format only. The order and limit are those of ENNReal. -/
def pack (x : ℝ≥0∞) : ℝ := if x = ∞ then -1 else x.toReal
def unpack (x : ℝ) : ℝ≥0∞ := if x < 0 then ∞ else ENNReal.ofReal x
theorem roundTrip (x : ℝ≥0∞) : unpack (pack x) = x := by
  by_cases h : x = ∞
  · simp [h,unpack,pack]
  · simp [pack,unpack,h,not_lt.mpr ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h]

variable [MeasurableSpace p.World]
def mean (a : Physical p) (f : p.World → ℝ) := ∫⁻ w, ENNReal.ofReal (f w) ∂a.law
def hasLimit (v : ℕ → ℝ) := ∃ l, Tendsto (fun j => unpack (v j)) atTop (𝓝 l)
def decode (a : Physical p) : GInput p :=
  {a.raw with
    almostSure := fun e => ∀ᵐ w ∂a.law, e w
    visibleEvent := fun t e => ∃ s : Set p.World, @MeasurableSet _ (a.history t) s ∧
        ∀ᵐ w ∂a.law, w ∈ s ↔ e w
    expect := fun f => pack (mean a f)
    converges := hasLimit
    limitMean := fun v => pack (limUnder atTop fun i => unpack (v i))}

theorem laws (a : Physical p) : Laws (decode a) := by
  constructor
  · intro e f he h
    exact Filter.Eventually.mono (show ∀ᵐ w ∂a.law, e w from he) h
  · intro e f he hf
    exact Filter.Eventually.and (show ∀ᵐ w ∂a.law, e w from he) hf
  · intro t e he
    change ∀ i, ∃ s : Set p.World, @MeasurableSet _ (a.history t) s ∧
      ∀ᵐ w ∂a.law, w ∈ s ↔ e i w at he
    choose s hs hw using he
    refine ⟨⋃ i, s i,?_,?_⟩
    · exact @MeasurableSet.iUnion _ _ _ _ s hs
    · have all : ∀ᵐ w ∂a.law, ∀ i, w ∈ s i ↔ e i w :=
        ae_all_iff.mpr hw
      exact all.mono (fun w h => by simp only [Set.mem_iUnion,h])
  · rintro t e f ⟨s,h,he⟩ hf
    exact ⟨s,h,(he.and hf).mono fun _ hw => hw.1.trans hw.2⟩

def distance (d : GInput p) (x : GPlan p) (w : p.World) (k : ℕ) :=
  let a := x.startService w (x.order w k) + d.duration w (x.order w k)
  let b := x.startService w (x.order w k.succ)
  Grid.length (Grid.distAt (x.locX w) (x.locY w) a b)

theorem arc (a : Physical p) (ha : (gold p).accepts (decode a))
    (x : GPlan p) (hx : (gold p).feasible (decode a) x) :
    ∀ᵐ w ∂a.law, ∀ k, distance (decode a) x w k = road (decode a) x w k := by
  apply (laws a).mono _ _ ((laws a).meet _ _ ha.2.2
    ((laws a).meet _ _ hx.2.2.2.1 hx.2.2.2.2.1))
  rintro w ⟨inp,jobs,pa⟩ k
  let j := x.order w k
  have hn := add_nonneg ((inp j).1.trans (jobs.1 j).1) (inp j).2.1
  exact Grid.euclidean (x.locX w) (x.locY w) _ _ hn (jobs.2 k)
    (fun s t hs ht => (pa s hs).2 t ht)

/-- The manuscript integrates the actual velocity until the next job. -/
def driveTime (d : GInput p) (x : GPlan p) (w : p.World) (k : ℕ) :=
  let a := x.startService w (x.order w k) + d.duration w (x.order w k)
  let b := x.startService w (x.order w k.succ)
  ∫ t in Set.Ico a b, ‖deriv (fun u : ℝ => Complex.mk (x.locX w u) (x.locY w u)) t‖

theorem driveArc (a : Physical p) (ha : (gold p).accepts (decode a))
    (x : GPlan p) (hx : (gold p).feasible (decode a) x) :
    ∀ᵐ w ∂a.law, ∀ k, distance (decode a) x w k = driveTime (decode a) x w k := by
  apply (laws a).mono _ _ ((laws a).meet _ _ ha.2.2
    ((laws a).meet _ _ hx.2.2.2.1 hx.2.2.2.2.1))
  rintro w ⟨inp,jobs,pa⟩ k
  let j := x.order w k
  have hn := add_nonneg ((inp j).1.trans (jobs.1 j).1) (inp j).2.1
  exact Grid.travelTime (x.locX w) (x.locY w) _ _ hn (jobs.2 k)
    (fun s t hs ht => (pa s hs).2 t ht)

abbrev segment (p : GParam) := GInput p → GPlan p → p.World → ℕ → ℝ
def mileage (f : segment p) (a : Physical p) (x : GPlan p) (j : ℕ) : ℝ≥0∞ :=
  mean a (fun w => sSup (Set.range (fun k : ℕ =>
    if x.order w k.succ = j then f (decode a) x w k else 0)))

theorem sameMileage (a : Physical p) (ha : (gold p).accepts (decode a))
    (x : GPlan p) (hx : (gold p).feasible (decode a) x) :
    mileage distance a x = mileage road a x := by
  funext j
  apply lintegral_congr_ae
  apply (arc a ha x hx).mono
  intro w hw
  simp only [hw]

theorem sameTime (a : Physical p) (ha : (gold p).accepts (decode a))
    (x : GPlan p) (hx : (gold p).feasible (decode a) x) :
    mileage distance a x = mileage driveTime a x := by
  funext j
  apply lintegral_congr_ae
  apply (driveArc a ha x hx).mono
  intro w hw
  simp only [hw]

def driving (f : segment p) (a : Physical p) (x : GPlan p) :=
  ∃ l : ℝ≥0∞, l ≠ ∞ ∧ Tendsto (mileage f a x) atTop (𝓝 l)

theorem convergesRoad (a : Physical p) (x : GPlan p) (h : driving road a x) :
    travel (decode a) x := by
  obtain ⟨l,_,hl⟩ := h
  change ∃ v, Tendsto (fun j => unpack (pack (mileage road a x j))) atTop (𝓝 v)
  exact ⟨l,by simpa only [roundTrip] using hl⟩

def performance (a : Physical p) (x : GPlan p) (i : ℕ) :=
  mean a (fun w => x.startService w i + a.raw.duration w i - a.raw.arrival w i)

theorem objective (a : Physical p) (x : GPlan p) :
    unpack ((gold p).value (decode a) x) = limUnder atTop (performance a x) ∧
    unpack ((submitted p).value (decode a) x) = limUnder atTop (performance a x) := by
  suffices unpack (pack (limUnder atTop fun j => unpack (pack (performance a x j)))) =
      limUnder atTop (performance a x) from ⟨this,this⟩
  simp only [roundTrip]

def reference (p : GParam) [MeasurableSpace p.World] :
    ModelJudge.Model (Physical p) (GPlan p) ℝ≥0∞ where
  Raw := fun _ => GPlan p
  accepts := fun a => (gold p).accepts (decode a)
  feasible := fun a x => (gold p).feasible (decode a) x ∧ driving distance a x
  observe := fun a x => (gold p).observe (decode a) x
  value := fun a x => unpack ((gold p).value (decode a) x)
  sense := (gold p).sense

def proposal (p : GParam) [MeasurableSpace p.World] :
    ModelJudge.Model (Physical p) (GPlan p) ℝ≥0∞ where
  Raw := fun _ => GPlan p
  accepts := fun a => (submitted p).accepts (decode a)
  feasible := fun a x => (submitted p).feasible (decode a) x ∧ driving driveTime a x
  observe := fun a x => (submitted p).observe (decode a) x
  value := fun a x => unpack ((submitted p).value (decode a) x)
  sense := (submitted p).sense
end Repairman
open Repairman

theorem effective (p : GParam) [MeasurableSpace p.World] :
    PlanGraph.Equivalent (reference p) (proposal p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro a ha x ⟨hx,drive⟩
    have byGrid : driving road a x := by
      unfold driving
      rw [← sameMileage a ha x hx]
      exact drive
    have bySpeed : driving driveTime a x := by
      unfold driving
      rw [← sameTime a ha x hx]
      exact drive
    exact ⟨x,⟨(feas _ (laws a) x).mp ⟨hx,convergesRoad a x byGrid⟩,bySpeed⟩,rfl,rfl⟩
  · rintro a ha x ⟨hx,drive⟩
    have h := ((feas _ (laws a) x).mpr hx).1
    refine ⟨x,⟨h,?_⟩,rfl,rfl⟩
    unfold driving
    rw [sameTime a ha x h]
    exact drive
example (p : GParam) [MeasurableSpace p.World] :
    PlanGraph.Equivalent (reference p) (proposal p) := effective p

end
#print axioms Grid.euclidean
#print axioms Repairman.arc
#print axioms Repairman.driveArc
#print axioms Repairman.objective
#print axioms effective

#check effective
