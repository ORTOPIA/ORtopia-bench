import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open WholeReference
open scoped BigOperators

private theorem priceSwitch (a c : ℝ) (b : Bool) (hc : 0 ≤ c) (ha : c ≤ a) :
    a - c ≤ a * (1 - (if b then (1:ℝ) else 0)) ↔
    ((if b then (1:ℝ) else 0) = 1 → c = a) := by
  cases b
  · simpa using hc
  · simp
    constructor <;> intro <;> linarith

private def wt {p} (d : Input p) (a : A p) (i : F a) : ℝ :=
  if d.truck a then 0 else 720 / (2 * (d.freq a i:ℝ))
private def fare {p} (d : Input p) (x : Plan p) (k : K p) := d.demand k*x.marginalCost k - d.outside k*x.outsideVolume k
private def cost {p} (d : Input p) (x : Plan p) (k : K p) (l : L k) :=
  (d.timeValue k*d.travel k l + d.reliabilityValue k*d.unreliable k l + d.variableCost k l)*x.volume k l

theorem costProof (p : GParam) (d : GInput p) (z : (submitted p).Raw d)
    (h : (submitted p).feasible d z) :
    (gold p).value d z.1 = (submitted p).value d z ∧
    ∀ k, 0 ≤ z.1.marginalCost k ∧
      d.outside k-z.1.marginalCost k ≤ d.outside k*(1-(if z.1.outsideChosen k then (1:ℝ) else 0)) ∧
      (p.competitor k = true → d.rival k-z.1.marginalCost k ≤ d.rival k*(1-(if z.1.rivalChosen k then (1:ℝ) else 0))) := by
  have ho := h.2.2.2.2.2.1
  have hr := h.2.2.2.2.2.2.1
  have hv := h.2.2.2.2.2.2.2.2.2
  constructor
  · let x := z.1
    have price : (∑ k, (fare d x k - d.rival k*x.rivalVolume k)) =
        (∑ k, fare d x k) - (∑ k, if p.competitor k = true then d.rival k*x.rivalVolume k else 0) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split
      · rfl
      · rename_i hn
        simp [x,((hr k).2 hn).2]
    have delay : (∑ k, ∑ l, ∑ a, ∑ i, (d.timeValue k+d.waitCost)*wt d a i*x.assigned k l a i) =
        (∑ k, ∑ l, ∑ a, if (¬ d.truck a = true) ∧ a ∈ d.path k l then
          (∑ i, (d.timeValue k+d.waitCost)*(if ¬ d.truck a = true then 720 / (2*(d.freq a i:ℝ)) else 0)*x.assigned k l a i) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro a _
      split
      · rename_i yes
        simp [wt,yes.1]
      · rename_i no
        apply Finset.sum_eq_zero
        intro i _
        rw [show x.assigned k l a i = 0 from (hv k l a i).2 no,mul_zero]
    change (∑ k, (fare d x k - d.rival k*x.rivalVolume k)) - (∑ k, ∑ l, cost d x k l) -
      (∑ k, ∑ l, ∑ a, ∑ i, (d.timeValue k+d.waitCost)*wt d a i*x.assigned k l a i) - _ = _
    rw [price,delay]
    rw [← sub_add_eq_sub_sub _ (∑ k, ∑ l, cost d x k l)]
    rw [← Finset.sum_add_distrib]
    have mix (k : K p) (f : L k → ℝ) : (∑ l, cost d x k l) + (∑ l, f l) =
        ∑ l, (cost d x k l + f l) := (Finset.sum_add_distrib).symm
    simp only [mix]
    rfl
  · intro k
    have a := ho k
    refine ⟨a.1,(priceSwitch _ _ _ a.1 a.2.1).mpr a.2.2.2.2,?_⟩
    intro hk
    have b := (hr k).1 hk
    exact (priceSwitch _ _ _ a.1 b.1).mpr b.2.2.2
set_option maxHeartbeats 2600000
namespace Freight
variable {p : GParam}

def bit (b : Bool) : ℝ := if b then 1 else 0
def delay (d : Input p) (a : A p) (i : F a) : ℝ :=
  if ¬ d.truck a = true then 720 / (2 * (d.freq a i:ℝ)) else 0
theorem actual (d : Input p) (a : A p) (i : F a) : delay d a i = wt d a i := by
  by_cases h : d.truck a = true <;> simp [delay,wt,h]

def best (d : Input p) (a : A p) : ℝ :=
  Classical.epsilon (fun z : ℝ => (∃ i, z = wt d a i) ∧ ∀ i, wt d a i ≤ z)
def maximal (d : Input p) (v : A p → ℝ) :=
  ∀ a, (∀ i, v a ≥ delay d a i) ∧ ∃ i, v a = delay d a i

theorem found (d : Input p) (hd : (gold p).accepts d) :
    maximal d (best d) := by
  intro a
  have h : ∃ z : ℝ, (∃ i, z = wt d a i) ∧ ∀ i, wt d a i ≤ z := by
    have nonempty : (Finset.univ : Finset (F a)).Nonempty :=
      ⟨⟨0,(hd.1 a).1⟩,Finset.mem_univ _⟩
    obtain ⟨i, _, top⟩ := Finset.exists_max_image Finset.univ (wt d a) nonempty
    exact ⟨wt d a i,⟨i,rfl⟩,fun j => top j (Finset.mem_univ _)⟩
  have b : (∃ i, best d a = wt d a i) ∧ ∀ i, wt d a i ≤ best d a :=
    Classical.epsilon_spec h
  simp only [actual]
  exact ⟨b.2,b.1⟩

theorem uniqueTop (d : Input p) (hd : (gold p).accepts d)
    {v : A p → ℝ} (hv : maximal d v) : v = best d := by
  funext a
  obtain ⟨ha,i,hi⟩ := hv a
  obtain ⟨hb,j,hj⟩ := found d hd a
  exact le_antisymm (hi.trans_le (hb i)) (hj.trans_le (ha j))

theorem noRepeat (d : Input p) (hd : (gold p).accepts d) (k : K p) (l : L k) :
    (d.path k l).Nodup := by
  have h := (((hd.2 k).2.1 (d.path k l)).mp ⟨l,rfl⟩).2
  exact List.Nodup.of_map d.head (List.nodup_cons.mp h).2

theorem gather (as : List (A p)) (h : as.Nodup) (f : A p → ℝ) :
    (∑ a, if a ∈ as then f a else 0) = (as.map f).sum := by
  induction as with
  | nil => simp
  | cons b as ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    have point (a : A p) : (if a ∈ b :: as then f a else 0) =
        (if b = a then f a else 0) + (if a ∈ as then f a else 0) := by
      by_cases e : b = a
      · subst a; simp [h1]
      · simp [e,Ne.symm e]
    simp only [point, Finset.sum_add_distrib, ih h2]
    simp

def used (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ i, delay d a i * bit (x.chooseFreq a i)
def taken (d : Input p) (x : Plan p) (a : A p) : ℝ :=
  ∑ i, wt d a i * bit (x.chooseFreq a i)
def total (d : Input p) (k : K p) (l : L k) (f : A p → ℝ) : ℝ :=
  ∑ a, if a ∈ d.path k l then f a else 0
theorem usedCost (d : Input p) (hd : (gold p).accepts d) (x : Plan p) (k : K p) (l : L k) :
    total d k l (used d x) = ((d.path k l).map (taken d x)).sum := by
  have h : used d x = taken d x := by
    funext a
    simp only [used,taken,actual]
  rw [h]
  exact gather _ (noRepeat d hd k l) _

def pathRules (d : Input p) (x : Plan p) (k : K p) (l : L k) (w u : ℝ) :=
  let c := d.timeValue k * (d.travel k l + w) + d.reliabilityValue k * d.unreliable k l
  let m := d.outside k + d.timeValue k * (d.travel k l + u) + d.reliabilityValue k * d.unreliable k l
  0 ≤ x.volume k l ∧ x.volume k l ≤ d.demand k * bit (x.selected k l) ∧
    0 ≤ x.price k l ∧ x.price k l ≤ d.outside k ∧ 0 ≤ x.price k l + c - x.marginalCost k ∧
    x.price k l + c - x.marginalCost k ≤ m * (1 - bit (x.selected k l)) ∧
    d.travel k l + w ≤ d.deadline k + (d.travel k l + u) * (1 - bit (x.selected k l))

theorem routes (d : Input p) (hd : (gold p).accepts d) (x : Plan p) (v : A p → ℝ)
    (hv : maximal d v) (k : K p) (l : L k) :
    pathRules d x k l (total d k l (used d x)) (total d k l v) ↔
    pathRules d x k l ((d.path k l).map (taken d x)).sum ((d.path k l).map (best d)).sum := by
  rw [uniqueTop d hd hv, usedCost d hd x k l]
  exact iff_of_eq (congrArg (pathRules d x k l _) (gather _ (noRepeat d hd k l) _))

theorem reverse (d : Input p) (hd : (gold p).accepts d)
    (z : (submitted p).Raw d) (hz : (submitted p).feasible d z) :
    (gold p).feasible d z.1 := by
  have sw := (costProof p d z hz).2
  obtain ⟨top,sched,_,dem,cap,out,comp,choose,time,assign⟩ := hz
  refine ⟨fun a => ⟨(sched a).1,(cap a).2⟩,?_,?_,?_⟩
  · intro k
    obtain ⟨mc,ub,nn,bound,_⟩ := out k
    refine ⟨?_,nn,bound,(sw k).2.1,mc,ub,?_,?_⟩
    · have h := dem k
      by_cases hc : p.competitor k = true
      · rw [if_pos hc] at h
        exact h
      · rw [if_neg hc] at h
        rw [((comp k).2 hc).2]
        exact h
    · intro hc
      obtain ⟨u,v,w,_⟩ := (comp k).1 hc
      exact ⟨u,v,w,(sw k).2.2 hc⟩
    · intro hc
      obtain ⟨b,c⟩ := (comp k).2 (by simp [hc])
      refine ⟨?_,c⟩
      by_cases ht : z.1.rivalChosen k = true
      · norm_num [ht] at b
      · exact Bool.eq_false_iff.mpr ht
  · intro k l
    obtain ⟨a,b,c,e,f,g⟩ := choose k l
    exact (routes d hd z.1 z.2 top k l).mp ⟨c,e,a,b,f,g,time k l⟩
  · intro k l a i
    have h := assign k l a i
    split
    · rename_i pos
      obtain ⟨pa,tr⟩ := pos
      obtain ⟨n,_,v,b,c⟩ := h.1 ⟨by simp [tr],pa⟩
      exact ⟨n,v,b,c⟩
    · rename_i neg
      exact h.2 (fun e => neg ⟨e.2,Bool.eq_false_iff.mpr e.1⟩)

/-- Physical signs from the original model. It suffices that time
    value and the zero-wait generalized time charge are nonnegative. -/
def Charges (d : Input p) : Prop :=
  (∀ k, 0 ≤ d.timeValue k) ∧
    (∀ k l, 0 ≤ d.timeValue k * d.travel k l + d.reliabilityValue k * d.unreliable k l)

theorem used_nonneg (d : Input p) (x : Plan p) (a : A p) : 0 ≤ used d x a := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · unfold delay
    split
    · exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    · exact le_rfl
  · unfold bit
    split <;> norm_num

theorem total_nonneg (d : Input p) (x : Plan p) (k : K p) (l : L k) :
    0 ≤ total d k l (used d x) := by
  apply Finset.sum_nonneg
  intro a _
  split
  · exact used_nonneg _ _ _
  · exact le_rfl

theorem generalized (d : Input p) (pos : Charges d) (x : Plan p) (k : K p) (l : L k) :
    0 ≤ d.timeValue k * (d.travel k l + total d k l (used d x)) +
      d.reliabilityValue k * d.unreliable k l := by
  rw [mul_add,add_right_comm]
  exact add_nonneg (pos.2 k l) (mul_nonneg (pos.1 k) (total_nonneg d x k l))

theorem forward (d : Input p) (hd : (gold p).accepts d) (pos : Charges d)
    (x : Plan p) (hx : (gold p).feasible d x) :
    (submitted p).feasible d (x,best d) := by
  have route (k : K p) (l : L k) :=
    (routes d hd x (best d) (found d hd) k l).mpr (hx.2.2.1 k l)
  refine ⟨found d hd,fun a => ⟨(hx.1 a).1,used_nonneg d x a⟩,
    fun k l => ⟨total_nonneg d x k l,generalized d pos x k l⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k
    by_cases hc : p.competitor k = true
    · rw [if_pos hc]
      exact (hx.2.1 k).1
    · rw [if_neg hc]
      have h := (hx.2.1 k).1
      rw [((hx.2.1 k).2.2.2.2.2.2.2 (Bool.eq_false_iff.mpr hc)).2] at h
      exact h
  · intro a
    refine ⟨?_,(hx.1 a).2⟩
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro l _
    split
    · exact (route k l).1
    · exact le_rfl
  · intro k
    obtain ⟨_,a,b,c,m,e,_,_⟩ := hx.2.1 k
    exact ⟨m,e,a,b,(priceSwitch _ _ (x.outsideChosen k) m e).mp c⟩
  · intro k
    obtain ⟨_,_,_,_,m,_,a,b⟩ := hx.2.1 k
    constructor
    · intro hc
      obtain ⟨u,n,v,t⟩ := a hc
      exact ⟨u,n,v,(priceSwitch _ _ (x.rivalChosen k) m u).mp t⟩
    · intro hc
      obtain ⟨f,v⟩ := b (Bool.eq_false_iff.mpr hc)
      exact ⟨by simp [f],v⟩
  · intro k l
    obtain ⟨a,b,c,e,f,g,_⟩ := route k l
    exact ⟨c,e,a,b,f,g⟩
  · exact fun k l => (route k l).2.2.2.2.2.2
  · intro k l a i
    have h := hx.2.2.2 k l a i
    constructor
    · intro yes
      have hy : a ∈ d.path k l ∧ d.truck a = false :=
        ⟨yes.2,Bool.eq_false_iff.mpr yes.1⟩
      rw [if_pos hy] at h
      obtain ⟨nonneg,v,b,c⟩ := h
      refine ⟨nonneg,?_,v,b,c⟩
      have hbit : bit (x.chooseFreq a i) ≤ 1 := by unfold bit; split <;> norm_num
      exact b.trans (mul_le_of_le_one_right (le_of_lt (hd.2 k).2.2.1) hbit)
    · intro no
      have hn : ¬(a ∈ d.path k l ∧ d.truck a = false) :=
        fun hg => no ⟨by simp [hg.2],hg.1⟩
      rw [if_neg hn] at h
      exact h
end Freight

theorem effective (p : GParam) : PlanGraph.Equivalent
    {gold p with accepts := fun d => (gold p).accepts d ∧ Freight.Charges d} (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    have hz := Freight.forward d h.1 h.2 x hx
    exact ⟨(x,Freight.best d),hz,rfl,(costProof p d _ hz).1.symm⟩
  · intro d h z hz
    exact ⟨z.1,Freight.reverse d h.1 z hz,rfl,(costProof p d z hz).1⟩
end
#print axioms effective


#check effective

#check effective
