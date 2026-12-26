import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral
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
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
namespace Rebates
open WholeReference MeasureTheory Finset
def demand (f : ℝ → ℝ) (q : ℝ) := ∫ z, if z ≥ 0 ∧ z ≤ q then 1 - f z else 0
def right (f : ℝ → ℝ) (q : ℝ) (n : ℕ) :=
  let k : ℕ := 2^n
  let w := q/(k:ℝ)
  w * ∑ i ∈ range k, (1-f ((i+1:ℝ)*w))
theorem bounds {f : ℝ → ℝ} (hf : distribution f) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    right f q n ≤ demand f q ∧ demand f q ≤ right f q n + q/(2:ℝ)^n := by
  let k : ℕ := 2^n
  let w := q/(k:ℝ)
  let a (i : ℕ) := (i:ℝ)*w
  let h (x : ℝ) := 1 - f x
  have kp : 0 < (k:ℝ) := by dsimp only [k]; positivity
  have wp : 0 ≤ w := div_nonneg hq kp.le
  have az : a 0 = 0 := by simp [a]
  have ak : a k = q := mul_div_cancel₀ q kp.ne'
  have H : Antitone h := fun _ _ t => sub_le_sub_left (hf.2.1 t) _
  have d : demand f q = ∫ z in (0:ℝ)..q, h z := by
    rw [intervalIntegral.integral_of_le hq, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
    simp only [demand,Set.indicator,Set.mem_Icc,h,ge_iff_le]
  have s := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=k) (μ:=volume)
    (fun _ _ => H.intervalIntegrable)
  rw [az,ak,← d] at s
  have r : right f q n = w * ∑ i ∈ range k, h (a (i+1)) := by
    simp [right,k,w,h,a]
  have step (i : ℕ) : a (i+1)-a i = w := by simp [a,add_mul]
  have inc (i : ℕ) : a i ≤ a (i+1) := sub_nonneg.mp ((step i).symm ▸ wp)
  rw [r,← s]
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    have e := intervalIntegral.integral_mono_on (μ:=volume) (inc i)
      (intervalIntegrable_const (c:=h (a (i+1)))) H.intervalIntegrable
      (fun _ hx => H hx.2)
    rwa [intervalIntegral.integral_const,smul_eq_mul,step] at e
  · apply le_trans (b:=w*∑ i ∈ range k, h (a i))
    · rw [mul_sum]
      apply sum_le_sum
      intro i _
      have e := intervalIntegral.integral_mono_on (μ:=volume) (inc i)
        H.intervalIntegrable (intervalIntegrable_const (c:=h (a i))) (fun _ hx => H hx.1)
      rwa [intervalIntegral.integral_const,smul_eq_mul,step] at e
    · have t : (∑ i ∈ range k, h (a i)) - (∑ i ∈ range k, h (a (i+1))) ≤ 1 := by
        rw [← sum_sub_distrib,sum_range_sub' (fun i => h (a i)),az,ak]
        dsimp only [h]
        linarith [(hf.1 0).1,(hf.1 q).2.1]
      have e : w = q/(2:ℝ)^n := by simp [w,k]
      rw [← e]
      linarith [mul_le_mul_of_nonneg_left t wp]
theorem exactDemand {f : ℝ → ℝ} (hf : distribution f) {q : ℝ} (hq : 0 ≤ q) :
    demand f q = units f q := by
  let A := Set.range (right f q)
  have upper : ∀ z ∈ A, z ≤ demand f q := by
    rintro _ ⟨n,rfl⟩
    exact (bounds hf hq n).1
  change demand f q = sSup A
  apply le_antisymm _ (csSup_le (Set.range_nonempty _) upper)
  by_contra! lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (q/(demand f q - sSup A)) (show (1:ℝ)<2 by norm_num)
  have eps : q/(2:ℝ)^n < demand f q - sSup A :=
    (div_lt_iff (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff (sub_pos.mpr lt)).mp hn)
  have u := le_csSup (show BddAbove A from ⟨demand f q,upper⟩) (show right f q n ∈ A from ⟨n,rfl⟩)
  linarith [(bounds hf hq n).2]
def rev (d : Market) (b : Bool) (x : Contract) := (d.retail+x.rebate)*demand (d.cdf b) x.amount-x.transfer
def val (d : Market) (b : Bool) (x : Contract) := x.transfer-d.cost*x.amount-x.rebate*demand (d.cdf b) x.amount
def base (d : Market) (x : Contract) := mixture d (rev d true x) (rev d false x)
variable {d : Market}
theorem revEq (hf : ∀ b, distribution (d.cdf b)) {x : Contract} (hx : domain x) (b : Bool) :
    rev d b x = retailer d (some b) x := by
  unfold rev; rw [exactDemand (hf b) hx.1]; rfl
theorem valEq (hf : ∀ b, distribution (d.cdf b)) {x : Contract} (hx : domain x) (b : Bool) :
    val d b x = producer d (some b) x := by
  unfold val; rw [exactDemand (hf b) hx.1]; rfl
theorem baseEq (hf : ∀ b, distribution (d.cdf b)) {x : Contract} (hx : domain x) :
    base d x = retailer d none x := by
  unfold base
  rw [revEq hf hx,revEq hf hx]; simp only [retailer,sales,mixture]; ring

theorem both (p : GParam) (hd : (gold p).accepts d) (x : GPlan p) :
    ((submitted p).feasible d x ↔ (gold p).feasible d x) ∧
    ((gold p).feasible d x → (submitted p).value d x = (gold p).value d x) := by
  have hf := hd.2.2.1
  cases p with
  | false =>
    constructor
    · change (domain x ∧ 0 ≤ base d x ∧ mixture d (max (rev d true x) 0) (max (rev d false x) 0) -
        d.forecastingCost ≤ base d x) ↔ feasible d false x
      rw [feasible]
      apply and_congr_right
      intro h
      rw [baseEq hf h,revEq hf h,revEq hf h]
    · intro h
      change mixture d (val d true x) (val d false x) = producer d none x
      have a : domain x := h.1
      rw [valEq hf a, valEq hf a]
      simp only [producer,sales,mixture]
      ring
  | true =>
    obtain ⟨hi,lo⟩ := x
    constructor
    · change ((domain hi ∧ domain lo) ∧ 0 ≤ rev d true hi ∧ rev d true lo ≤ rev d true hi ∧
        0 ≤ rev d false lo ∧ rev d false hi ≤ rev d false lo ∧
        max 0 (max (base d hi) (base d lo)) ≤ mixture d (rev d true hi) (rev d false lo)-d.forecastingCost)
          ↔ feasible d true (hi,lo)
      simp only [feasible,and_assoc,max_le_iff]
      apply and_congr_right
      intro a
      apply and_congr_right
      intro b
      rw [baseEq hf a,baseEq hf b,revEq hf a,revEq hf a,revEq hf b,revEq hf b]
      simp only [and_comm,and_left_comm,and_assoc]
    · intro h
      change mixture d (val d true hi) (val d false lo) =
        mixture d (producer d (some true) hi) (producer d (some false) lo)
      rw [valEq hf (show domain hi from h.1), valEq hf (show domain lo from h.2.1)]
end Rebates
open Rebates
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x,(both p hd x).1.mpr hx,rfl,(both p hd x).2 hx⟩
  · intro d hd x hx
    have h := (both p hd x).1.mp hx
    exact ⟨x,h,rfl,((both p hd x).2 h).symm⟩
end
#print axioms Rebates.bounds
#print axioms Rebates.exactDemand
#print axioms Rebates.both
#print axioms effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Rebates.bounds
#check Rebates.exactDemand
#check Rebates.both
#check effective
