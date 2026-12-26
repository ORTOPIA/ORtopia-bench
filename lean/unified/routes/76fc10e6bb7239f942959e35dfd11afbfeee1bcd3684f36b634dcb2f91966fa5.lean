import Upgrade
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面按列出的中心组及日期约束吞吐，原稿 earlyQuota、quotaBalance、scenarioQuota 使用逐组逐日的额度矩阵。
open private WholeReference.groupUse WholeReference.bit from WholeReference
variable {p : GParam}
def upper (p : GParam) := p.known * p.centers + ∑ w, p.newRequests w * p.centers
def fill (d : GInput p) : GInput p :=
  {d with limited := fun _ _ => true,
          throughput := fun g t => if d.limited g t then d.throughput g t else upper p}
def pad (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with throughput := fun g t =>
    if d.limited g t then x.throughput g t else if p.firstEnd < t.val then
      (upper p : ℝ) - WholeReference.groupUse d x.known g t else 0}
def strip (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with throughput := fun g t => if d.limited g t then x.throughput g t else 0}
theorem countBound (d : GInput p) {n : Nat} (x : Allocation p n) (g : G p) (t : T p) :
    WholeReference.groupUse d x g t ≤ ((n * p.centers : Nat) : ℝ) := by
  unfold WholeReference.groupUse
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : L p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro l hl
      cases a : d.member g l <;> cases b : x.dock i l t <;> norm_num [WholeReference.bit]
    _ = _ := by simp [L]
theorem knownBound (d : GInput p) (x : GPlan p) (g : G p) (t : T p) :
    WholeReference.groupUse d x.known g t ≤ (upper p : ℝ) := by
  exact le_trans (countBound d x.known g t) (Nat.cast_le.mpr (Nat.le_add_right _ _))
theorem extraBound (d : GInput p) (x : GPlan p) (w : O p) (g : G p) (t : T p) :
    WholeReference.groupUse d (x.future w) g t ≤ (upper p : ℝ) - WholeReference.groupUse d x.known g t := by
  rw [le_sub_iff_add_le,add_comm]
  refine (add_le_add (countBound d x.known g t) (countBound d (x.future w) g t)).trans ?_
  unfold upper
  rw [Nat.cast_add]
  apply add_le_add le_rfl
  apply Nat.cast_le.mpr
  exact Finset.single_le_sum (f := fun v => p.newRequests v * p.centers)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
theorem encoded (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (gold p).feasible (fill d) (pad d x) := by
  obtain ⟨a,b,c,e,f,j⟩ := h
  refine ⟨a,b,c,?_,?_,j⟩
  · intro g t
    cases l : d.limited g t
    · have bound := knownBound d x g t
      have nn := sub_nonneg.mpr bound
      by_cases ht : p.firstEnd < t.val <;>
        simp [WholeReference.groupUse] at bound nn <;> simp [fill,pad,l,ht,WholeReference.groupUse,bound,nn]
    · simpa [fill,pad,l,WholeReference.groupUse] using e g t
  · intro w
    refine ⟨(f w).1,(f w).2.1,?_,(f w).2.2.2⟩
    intro g t _ ht
    cases l : d.limited g t
    · simpa [fill,pad,l,ht,WholeReference.groupUse] using extraBound d x w g t
    · simpa [fill,pad,l,WholeReference.groupUse] using (f w).2.2.1 g t l ht
theorem decoded (d : GInput p) (x : GPlan p) (h : (gold p).feasible (fill d) x) :
    (gold p).feasible d (strip d x) := by
  obtain ⟨a,b,c,e,f,j⟩ := h
  refine ⟨a,b,c,?_,?_,j⟩
  · intro g t
    cases l : d.limited g t
    · simp [strip,l]
    · simpa [fill,strip,l,WholeReference.groupUse] using e g t
  · intro w
    refine ⟨(f w).1,(f w).2.1,?_,(f w).2.2.2⟩
    intro g t l ht
    simpa [fill,strip,l,WholeReference.groupUse] using (f w).2.2.1 g t rfl ht
theorem inverse (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    strip d (pad d x) = x := by
  have e : (strip d (pad d x)).throughput = x.throughput := by
    funext g t
    cases l : d.limited g t
    · simpa [pad,strip,l] using
        (show 0 = x.throughput g t from by simpa [l] using Eq.symm (show x.throughput g t = 0 from by simpa [l] using (h.2.2.2.1 g t).2))
    · simp [strip,pad,l]
  change {x with throughput := (strip d (pad d x)).throughput} = x
  rw [e]
def output (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with
    accepts := fun d => (submitted p).accepts (fill d)
    feasible := fun d x => (submitted p).feasible (fill d) x
    observe := strip
    value := fun d x => (submitted p).value (fill d) x }
theorem result (p : GParam) : PlanGraph.Equivalent (model p) (output p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    refine ⟨pad d x,?_,inverse d x h,rfl⟩
    exact (effective p (fill d) (fun _ _ => rfl) _).1.mp (encoded d x h)
  · intro d hd x h
    exact ⟨strip d x,decoded d x ((effective p (fill d) (fun _ _ => rfl) x).1.mpr h),rfl,rfl⟩

end R15
end
#check R15.result
#print axioms R15.result

