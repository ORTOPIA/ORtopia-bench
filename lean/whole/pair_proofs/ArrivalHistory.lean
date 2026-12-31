import PlanGraph
import Submission
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open WholeReference MeasureTheory
open scoped BigOperators
namespace ArrivalHistory
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
set_option autoImplicit false
variable {p : Parameter}

def epoch (w : Path) (n : ℕ) := ∑ j : Fin (n+1), (w j).1
theorem clock (w : Path) (n : ℕ) : epoch w n = arrival w n := by
  exact Fin.sum_univ_eq_sum_range (fun j => (w j).1) (n+1)

def posted (d : Input p) (n : ℕ) : ℝ :=
  if n = 0 then d.upper + 1 else d.upper + 2
def quote (d : Input p) : Policy := fun _ l => posted d l.length
def fill (d : Input p) (w : Path) (n : ℕ) (z : ℝ) : ℝ :=
  if epoch w n > 0 ∧ epoch w n ≤ d.horizon then
    (if (w n).2 ≥ posted d n then 1 else 0) *
      (if d.capacity - z ≥ 1 then 1 else 0)
  else 0

def sold (d : Input p) (w : Path) (n : ℕ) : ℝ :=
  fill d w n (∑ i : Fin n, sold d w i.val)
termination_by n
decreasing_by exact i.isLt

def raw (d : Input p) : (submitted p).Raw d :=
  (quote d, fun w n => (posted d n,sold d w n))

theorem validSet (d : Input p) (n : ℕ) :
    MeasurableSet {z : ℝ × (ℕ → ℝ) | z.1 > 0 ∧ z.1 ≤ d.horizon ∧
      ∀ j : Fin n, z.2 j.val > 0 ∧ z.2 j.val < z.1 ∧
       (j.val+1 < n → z.2 j.val < z.2 (j.val+1))} := by
  simp only [gt_iff_lt,Set.setOf_and,Set.setOf_forall]
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.iInter ?_))
  intro i
  have coord (k : ℕ) : Measurable (fun z : ℝ × (ℕ → ℝ) => z.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  refine (measurableSet_lt measurable_const (coord i.val)).inter
    ((measurableSet_lt (coord i.val) measurable_fst).inter (MeasurableSet.iInter ?_))
  intro _
  exact measurableSet_lt (coord i.val) (coord (i.val+1))

theorem noSales (d : Input p) (w : Path) (h : ∀ i, (w i).2 ≤ d.upper) (n : ℕ) :
    sold d w n = 0 := by
  have low : (w n).2 < posted d n := by
    have := h n
    unfold posted
    split <;> linarith
  rw [sold]
  simp [fill,not_le.mpr low]

theorem admissible (d : Input p) (hd : legal d)
    (supp : ∀ᵐ w ∂d.law, ∀ i, (w i).2 ≤ d.upper) :
    (submitted p).feasible d (raw d) := by
  letI : IsProbabilityMeasure d.law := ⟨hd.2.2.2.2.1.1⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n h
    simp only [raw,quote,List.length_map,List.length_range]
    exact Measurable.ite (validSet d n) measurable_const measurable_const
  · dsimp only [raw]
    intro n times h _
    refine ⟨fun _ => posted d n, fun t _ => ⟨?_,?_⟩⟩
    · exact fun e he => ⟨1,zero_lt_one,fun _ _ => by simpa using he⟩
    · intro _ e he
      exact ⟨1,zero_lt_one,fun _ _ => by simpa [raw,quote] using he⟩
  · dsimp only [raw]
    intro w n
    simp only [quote,List.length_map,List.length_range]
    split
    · refine ⟨trivial,?_⟩
      rw [sold]
      exact if_pos (by assumption)
    · rw [sold]
      exact if_neg (by assumption)
  · refine ⟨⌊d.capacity⌋₊,Nat.floor_le hd.2.1,?_,?_⟩
    · simpa using Nat.lt_floor_add_one d.capacity
    · apply Eq.trans _ (show (∫ _ : Path, (1 : ℝ) ∂d.law) = 1 by simp)
      apply integral_congr_ae
      filter_upwards [supp] with w hw
      simp only [raw,noSales d w hw,ite_self,tsum_zero]
      exact if_pos ⟨trivial, fun _ _ => ⟨0,by simp,Nat.zero_le _⟩⟩
  · apply (integrable_zero (Path) ℝ d.law).congr
    filter_upwards [supp] with w hw
    simp [raw,noSales d w hw]

open Filter
open scoped Topology ENNReal

theorem support (d : Input p) (hd : legal d) :
    ∀ᵐ w ∂d.law, ∀ k, (w k).2 ≤ d.upper := by
  letI : IsProbabilityMeasure d.law := ⟨hd.2.2.2.2.1.1⟩
  rw [ae_all_iff]
  intro k
  have hm : Measurable (fun w : Path => (w k).2) :=
    measurable_snd.comp (show Measurable (fun w : Path => w k) from measurable_pi_apply k)
  have hp : Measurable (fun w : Path => (w k).2 ≤ d.upper) :=
    measurableSet_setOf.mp (measurableSet_le hm measurable_const)
  rw [ae_iff_prob_eq_one hp]
  apply le_antisymm prob_le_one
  have ht : Tendsto (fun t : ℝ => -d.rate * t) atTop atBot := by
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd.2.2.1)
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal (1-Real.exp (-d.rate*t))) atTop (𝓝 1) := by
    simpa only [sub_zero,ENNReal.ofReal_one,Function.comp_def] using
      ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1:ℝ)) |>.sub
        (Real.tendsto_exp_atBot.comp ht))
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
  have hr := hd.2.2.2.2.1.2.1 {k} (fun _ => t) (fun _ => d.upper)
  have hu := (hd.2.2.2.2.2.1 d.upper).2.2.2 le_rfl
  simp only [Finset.prod_singleton,hu,mul_one,waitCDF,if_neg (not_lt.mpr h)] at hr
  rw [← hr]
  exact measure_mono fun w hw => (hw k (Finset.mem_singleton_self k)).2

-- One rejected arrival and no arrival leave the same sale list.
-- A constant mark-up before the first observation followed by a second
-- mark-up is feasible on every admissible market, without any trade.
theorem rejected (d : Input p) (hd : legal d) :
    ∃ x : (submitted p).Raw d, (submitted p).feasible d x ∧
      (∀ᵐ w ∂d.law, ∀ i : ℕ, (x.2 w i).2 = 0) ∧
      ∀ t u : ℝ, 0 < u → u < t → t ≤ d.horizon →
        ¬ ∃ y : Policy, y t [] = ((submitted p).observe d x) t [] ∧
          y t [] = ((submitted p).observe d x) t [(u,0)] := by
  refine ⟨raw d,admissible d hd (support d hd),?_,?_⟩
  · filter_upwards [support d hd] with w hw
    exact noSales d w hw
  · rintro t u _ _ _ ⟨y,h1,h2⟩
    have e : d.upper + 1 = d.upper + 2 := h1.symm.trans h2
    linarith

theorem originClosed (d : Input p) (x : (submitted p).Raw d)
    (h : (submitted p).feasible d x) (w : Path) (i : ℕ) (t : epoch w i ≤ 0) :
    (x.2 w i).2 = 0 := by
  have hh := h.2.2.1 w i
  dsimp only at hh
  unfold epoch at t
  split at hh
  · rename_i e
    exact False.elim (not_lt.mpr t e.1)
  · exact hh

theorem zeroPenalty (d : Input p) (x : (submitted p).Raw d) (h : (submitted p).feasible d x)
    (w : Path) (ks kr : ℝ) :
    ks * max (0 - ∑' i, if epoch w i ≤ 0 then (x.2 w i).2 else 0) 0 +
    kr * max (0 - ∑' i, if epoch w i ≤ 0 then (x.2 w i).1 * (x.2 w i).2 else 0) 0 = 0 := by
  have zero (i : ℕ) : (if epoch w i ≤ 0 then (x.2 w i).2 else 0) = 0 := by
    split
    · exact originClosed d x h w i (by assumption)
    · rfl
  have rev (i : ℕ) : (if epoch w i ≤ 0 then (x.2 w i).1 * (x.2 w i).2 else 0) = 0 := by
    split
    · rw [originClosed d x h w i (by assumption),mul_zero]
    · rfl
  simp [zero,rev]

end
end ArrivalHistory
#print axioms ArrivalHistory.clock
#print axioms ArrivalHistory.noSales
#print axioms ArrivalHistory.admissible
#print axioms ArrivalHistory.support
#print axioms ArrivalHistory.rejected
#print axioms ArrivalHistory.originClosed
#print axioms ArrivalHistory.zeroPenalty
