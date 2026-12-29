import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

def nonnegative {p : Parameter} (v : Dual p) : Prop :=
  (∀ t, 0 ≤ v.level t ∧ 0 ≤ v.window t) ∧ (∀ k l, 0 ≤ v.prefixLevel k l ∧ 0 ≤ v.prefixWindow k l)
def segmentSum {p : Parameter} (f : T p → ℝ) (a k : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ i ≤ k ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
def endSum {p : Parameter} (f : T p → ℝ) (a : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
def prefixNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (k : T p) (sign : ℝ) : ℝ :=
  ∑ l, if l ≤ k then d.delta * (d.chargeEfficiency * x.baseline l + sign * v.prefixLevel k l - d.drive l) +
    sign * d.runningBudget * v.prefixWindow k l else 0
def terminalNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (sign : ℝ) : ℝ :=
  ∑ l, (d.delta * (d.chargeEfficiency * x.baseline l + sign * v.level l - d.drive l) +
    sign * d.terminalBudget * v.window l)


def rows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=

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

def P : Parameter := ⟨2,3⟩
def D : Input P := ⟨fun _ _ => True,fun _ _ => 0,fun _ => 1,fun _ => 1,
    10,0,5,5,5,5,1/2,1,1,1,1,1,1,fun _ => 0,
    fun i => if i.val = 0 then 0 else if i.val = 1 then 3/5 else -3/5,
    fun i => if i.val = 0 then 0 else if i.val = 1 then -21/5 else 21/5⟩
def du : Dual P := ⟨fun _ => 0,fun _ => 0,fun _ _ => 1,fun _ _ => 0⟩
def X : Plan P := ⟨fun _ => 0,fun _ => 0,fun _ => 0,10,du,du⟩
theorem valid : (model P).accepts D := by
  refine ⟨?_,?_,?_,?_,⟨1,?_⟩,⟨1,?_⟩⟩ <;> norm_num [D]
theorem usable : (model P).feasible D X := by
  change rows D X
  norm_num [rows,D,X,du,nonnegative,segmentSum,endSum,prefixNet,terminalNet,
      P,T,N,Fin.forall_fin_succ,Fin.sum_univ_two]
  constructor
  · intro k
    constructor
    · have hb := Finset.card_le_univ (Finset.univ.filter (fun x : T P => x ≤ k))
      exact hb.trans (by norm_num [T,P])
    · change -(5:ℝ) ≤ ∑ x : Fin 2, if x ≤ k then -1 else 0
      rw [Fin.sum_univ_two]; split_ifs <;> norm_num
  · intro n
    have hn : n.val < 3 := n.isLt
    rcases (show n.val = 0 ∨ n.val = 1 ∨ n.val = 2 by omega) with h|h|h <;> norm_num [h]

theorem verified : ¬ (∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro he
  apply PlanGraph.refOnly (a := model P) (b := submitted P) D X valid usable _ (he P)
  rintro ⟨y,hy,hx,hv⟩
  change y = X at hx
  subst y
  have h := (hy.2.2.2.2.2.2.2.2.1 (1:Fin 2) (0:Fin 2) (by decide)).1
  exact one_ne_zero h

#print axioms verified
