import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p478Data 对应单构件单单元、两时段两费率一区间，首日 high 给出更新步，零步更新触发首次分配，贪心估时为1，参考战略成本及封锁费用均为0，启用段聚类值为2，精确报告为[(0,[(0,[2])])]。
-- ROWS: f22,f23,f24,f25,f26,f27,f29,f30,f31,f32,f33,f34,f35,f36,f37,f44
-- CAVEAT: 采用一般参数域，单区间的相邻求和为空，按原稿遍历全部候选时段，未指定的其余算子及目标由任意剩余模型补全，反例仅涉及此合法输入。

open RenewalMaintenance
open scoped BigOperators

abbrev P478Model := ModelJudge.Model (WholeReference.Input p478Grid)
  (WholeReference.Plan p478Grid) (WholeReference.Value p478Grid)

def p478Clip (j : Tariff p478Grid) (z : ℝ) : ℝ :=
  min (p478Data.boundary j.succ)
    (max (p478Data.boundary j.castSucc) z)

def p478WindowObjective (b : Slots p478Grid) : ℝ :=
  (∑ i, ∑ j : Tariff p478Grid,
    p478Data.traffic j *
      (p478Clip j (b i).hi - p478Clip j (b i).lo)) +
  p478Data.slotWeight * p478Data.slotFee *
    (∑ i, if (b i).hi ≤ lineEnd p478Data then (1 : ℝ) else 0)

def p478Due (h : Strategic p478Grid) : Finset (C p478Grid) :=
  Finset.univ.filter fun c => (h c).map Fin.val = some 0

def p478CoveredUnits (us : Finset (U p478Grid))
    (a : Clusters p478Grid) : Finset (U p478Grid) := by
  classical
  exact us.filter fun u =>
    ∃ s : Cluster p478Grid, covered (a s) (p478Data.position u)

-- 首轮有效时间取参考贪心估时，I 的三个下标依次表示首段前、首段后及次段后。
-- f27 保留最小化及其可行域，f37 对两个时段均调用 f34 的最大化。
def p478FirstRows (us : Finset (U p478Grid)) : Prop :=
  ∃ (E : ℝ) (b : Slots p478Grid) (T : Slot p478Grid → ℝ)
    (a : Slot p478Grid → Clusters p478Grid)
    (I : Fin 3 → Finset (U p478Grid)),
    E = estimate p478Data us ∧
    0 ≤ E ∧
    I 0 = us ∧
    midOK p478Data E b ∧
    (∀ b' : Slots p478Grid, midOK p478Data E b' →
      p478WindowObjective b ≤ p478WindowObjective b') ∧
    ∀ i : Slot p478Grid,
      T i = (b i).hi - (b i).lo ∧
      0 < T i ∧
      lowOK p478Data (T i) (a i) ∧
      (∀ a' : Clusters p478Grid, lowOK p478Data (T i) a' →
        lowValue p478Data p478Data.initial (I i.castSucc) a' ≤
        lowValue p478Data p478Data.initial (I i.castSucc) (a i)) ∧
      I i.succ = I i.castSucc \ p478CoveredUnits (I i.castSucc) (a i)

def p478SourceRows (plan : WholeReference.Plan p478Grid)
    (_v : WholeReference.Value p478Grid) : Prop :=
  ∀ (day : Daily p478Grid) (rest : WholeReference.Plan p478Grid),
    plan = day :: rest →
    (p478Due day.high).Nonempty →
    p478FirstRows (eligibleSet p478Data day.high)

def p478Candidate (m : P478Model) : P478Model :=
  Bound.atInput m p478Data p478SourceRows

-- 唯一单元的所属构件在零步更新，由 f35 得到到期集合非空。
theorem p478DueFromUnits (h : Strategic p478Grid)
    (hu : eligibleSet p478Data h ≠ ∅) :
    (p478Due h).Nonempty := by
  obtain ⟨u, hu'⟩ := Finset.nonempty_iff_ne_empty.mpr hu
  exact ⟨p478Data.component u,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, renewalAtZero.mp hu'⟩⟩

-- f23 截断到两个费率区间，f25 各项乘零费率，启用费用也为零。
theorem p478SourceWindowCost (b : Slots p478Grid) :
    p478WindowObjective b = 0 := by
  simp [p478WindowObjective, p478Data]

-- 从两层最优选择分别提取 f26 和 f33 的全部可行性条件。
-- 第二段即使终点超过5，f37 仍要求该段具有可行作业区间。
theorem p478FirstRowsNecessary (us : Finset (U p478Grid))
    (hr : p478FirstRows us) :
    p478Allocation p478Data := by
  obtain ⟨E, b, T, a, I, _, hE, _, hb, _, hall⟩ := hr
  refine ⟨E, b, T, a, hE, hb, ?_⟩
  intro i
  exact ⟨(hall i).1, (hall i).2.2.1⟩

theorem p478CandidateFaithful (m : P478Model) :
    p478FaithfulFragment (p478Candidate m) := by
  intro x hx day rest hp hu
  have hr := Bound.rowHolds m p478Data p478SourceRows x hx
  exact p478FirstRowsNecessary (eligibleSet p478Data day.high)
    (hr day rest hp (p478DueFromUnits day.high hu))

-- verified 已证明参考方案及精确报告可达，并由每段准备时间至少4、
-- 段间隔至少2及末端上界9推出任何隐藏首次分配均不可行。
theorem strictResult : ∀ m : P478Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p478Grid)
      (p478Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  exact (verified.2.2.2 (p478Candidate m) (p478CandidateFaithful m)).2

end
#print axioms strictResult
