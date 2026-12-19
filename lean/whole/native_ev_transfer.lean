import WholeReference
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open WholeReference
open scoped BigOperators
namespace NativeEV
noncomputable section
abbrev param : Parameter := ⟨4,3⟩
def data : Input param where
  allowed := fun b r => (∀ t, 0 ≤ b t ∧ b t ≤ 1) ∧ ∀ t, r t = 0
  bill := fun b _ => ∑ t, ((t.val:ℝ)+1)*b t
  chargeCap := fun _ => 1
  dischargeCap := fun _ => 1
  high := 10
  low := 0
  initialHigh := 5
  initialLow := 5
  terminalInitialHigh := 5
  terminalInitialLow := 5
  chargeEfficiency := 17/20
  dischargeEfficiency := 17/20
  delta := 1
  runningBudget := 1
  terminalBudget := 1
  runningWindow := 1
  terminalWindow := 1
  drive := fun t => (1+(t.val:ℝ))/100
  slope := fun n => if n.val=0 then 0 else if n.val=1 then 3/5 else -(3/5)
  intercept := fun n => if n.val=0 then 0 else if n.val=1 then -(21/5) else 21/5

theorem sourceAccepts : (model param).accepts data := by
  refine ⟨by norm_num [data],by norm_num [data],by norm_num [data],by norm_num [data],⟨1,by decide,by norm_num [data]⟩,⟨1,by decide,by norm_num [data]⟩⟩

-- Every submitted schedule-and-bill row fixes the entire baseline, in
-- particular its first coordinate. This remains true with duplicate rows.
theorem finiteProjection {ι : Type} [Fintype ι] (b : ι → T param → ℝ) :
    ∃ z : ℝ, z ∈ Set.Icc 0 1 ∧ ∀ i, b i 0 ≠ z := by
  classical
  let s := Finset.univ.image (fun i => b i 0)
  have hi : (Set.Icc (0:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  have ex : ∃ z ∈ Set.Icc (0:ℝ) 1, z ∉ s := by
    by_contra! no
    exact hi (s.finite_toSet.subset no)
  obtain ⟨z,hz,hs⟩ := ex
  refine ⟨z,hz,fun i h => hs ?_⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩

theorem missingInput (ι : Type) [Fintype ι] (b r : ι → T param → ℝ) :
    (model param).accepts data ∧
    ∃ v w, data.allowed v w ∧ ¬ ∃ i, ∀ t, v t = b i t ∧ w t = r i t := by
  obtain ⟨z,hz,out⟩ := finiteProjection b
  refine ⟨sourceAccepts,fun _=>z,fun _=>0,⟨fun _ => hz,fun _=>rfl⟩,?_⟩
  rintro ⟨i,h⟩
  exact out i (h 0).1.symm


def nilDual : Dual param := ⟨fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0⟩
def dispatch (z : ℝ) : Plan param := ⟨fun _ => z,fun _ => 0,fun _ => 0,100,nilDual,nilDual⟩

private def nonnegative {p : Parameter} (v : Dual p) : Prop :=
  (∀ t, 0 ≤ v.level t ∧ 0 ≤ v.window t) ∧ (∀ k l, 0 ≤ v.prefixLevel k l ∧ 0 ≤ v.prefixWindow k l)
private def segmentSum {p : Parameter} (f : T p → ℝ) (a k : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ i ≤ k ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
private def endSum {p : Parameter} (f : T p → ℝ) (a : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
private def prefixNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (k : T p) (sign : ℝ) : ℝ :=
  ∑ l, if l ≤ k then d.delta * (d.chargeEfficiency * x.baseline l + sign * v.prefixLevel k l - d.drive l) +
    sign * d.runningBudget * v.prefixWindow k l else 0
private def terminalNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (sign : ℝ) : ℝ :=
  ∑ l, (d.delta * (d.chargeEfficiency * x.baseline l + sign * v.level l - d.drive l) +
    sign * d.terminalBudget * v.window l)

private def physical {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
    d.allowed x.baseline x.regulation ∧ nonnegative x.upper ∧ nonnegative x.lower ∧
    (∀ k, 0 ≤ x.lossMargin k ∧ x.regulation k + x.baseline k ≤ d.chargeCap k ∧
      x.regulation k - x.baseline k ≤ d.dischargeCap k ∧
      d.chargeEfficiency * x.regulation k ≤ x.lossMargin k ∧
      x.regulation k / d.dischargeEfficiency - (1/d.dischargeEfficiency - d.chargeEfficiency) * x.baseline k ≤ x.lossMargin k) ∧
    0 ≤ d.high - d.initialHigh ∧ d.low - d.initialLow ≤ 0 ∧
    (∀ k, prefixNet d x x.upper k 1 ≤ d.high - d.initialHigh ∧
      d.low - d.initialLow ≤ prefixNet d x x.lower k (-1)) ∧
    (∀ n, (0 < d.slope n → terminalNet d x x.upper 1 ≤
       (x.terminalCost - d.intercept n) / d.slope n - d.terminalInitialHigh) ∧
      (d.slope n < 0 → (x.terminalCost - d.intercept n) / d.slope n - d.terminalInitialLow ≤
        terminalNet d x x.lower (-1)) ∧ (d.slope n = 0 → d.intercept n ≤ x.terminalCost)) ∧
    (∀ k l, l ≤ k →
      d.chargeEfficiency * x.regulation l ≤ x.upper.prefixLevel k l +
        segmentSum (x.upper.prefixWindow k) l k (d.runningWindow/d.delta) ∧
      x.lossMargin l ≤ x.lower.prefixLevel k l + segmentSum (x.lower.prefixWindow k) l k (d.runningWindow/d.delta)) ∧
    (∀ k, d.chargeEfficiency * x.regulation k ≤ x.upper.level k + endSum x.upper.window k (d.terminalWindow/d.delta) ∧
      x.lossMargin k ≤ x.lower.level k + endSum x.lower.window k (d.terminalWindow/d.delta))

theorem continuumFeasible (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (model param).feasible data (dispatch z) := by
  change physical data (dispatch z)
  unfold physical
  obtain ⟨lo,hi⟩ := hz
  refine ⟨⟨fun _=>⟨lo,hi⟩,fun _=>rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [nonnegative,nilDual,dispatch]
  · simp [nonnegative,nilDual,dispatch]
  · intro k
    norm_num [data,dispatch]
    exact ⟨hi,by linarith,lo⟩
  · norm_num [data]
  · norm_num [data]
  · intro k
    fin_cases k <;> norm_num [prefixNet,data,dispatch,nilDual,T, param, Fin.sum_univ_succ,Fin.le_def,Fin.val_succ] <;> (repeat' constructor) <;> linarith
  · intro n
    fin_cases n <;> norm_num [terminalNet,data,dispatch,nilDual,T, param, Fin.sum_univ_succ,Fin.le_def,Fin.val_succ] <;> linarith
  · intro k l _
    simp [segmentSum,dispatch,nilDual]
  · intro k
    simp [endSum,dispatch,nilDual]

theorem missingPlan (ι : Type) [Fintype ι] (b r : ι → T param → ℝ) :
    (model param).accepts data ∧ ∃ x : Plan param, (model param).feasible data x ∧
      ¬ ∃ i, ∀ t, x.baseline t = b i t ∧ x.regulation t = r i t := by
  obtain ⟨z,hz,out⟩ := finiteProjection b
  refine ⟨sourceAccepts,dispatch z,continuumFeasible z hz,?_⟩
  rintro ⟨i,h⟩
  exact out i (h 0).1.symm

def other : Input param := { data with chargeEfficiency := 9/10 }

theorem efficiencyDomain : (model param).accepts other ∧ other.chargeEfficiency ≠ 17/20 := by
  constructor
  · refine ⟨by norm_num [other,data],by norm_num [other,data],by norm_num [other,data],
      by norm_num [other,data],⟨1,by decide,by norm_num [other,data]⟩,⟨1,by decide,by norm_num [other,data]⟩⟩
  · norm_num [other]

#print axioms efficiencyDomain
#print axioms missingPlan
#print axioms sourceAccepts
#print axioms finiteProjection
#print axioms missingInput
end
end NativeEV
