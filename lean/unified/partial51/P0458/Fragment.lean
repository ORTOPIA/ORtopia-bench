import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: f01-f08, f10-f14, f16-f26, f30
-- CLAIM: 取 T=n=1、m=2、资源预算为一、探测预算为零、到达量为一，
-- 两个收益为一和三，概率各半，实际出现低收益子类型。
-- 参考模型存在目标值为二的可行公开计划，立即接受，实际收取一，
-- 接受标记下的第二阶段松弛价值为一，离线标杆为二。
-- 原式 f30 在同一实际分支强制第二阶段松弛价值为二。
-- 独立地，若按 f14 汇总该策略的逐期计入收益，也只能得到二。
-- 对所有忠实满足上述任一片段的模型，证明该公开计划和目标值不可达，
-- 从而排除其与 WholeReference.model 的整体图等价性。
-- LINK: 单期联合律由唯一公开类型及两个等概率子类型确定，实际路径概率为二分之一，
-- 属于原始公开输入域。参考模型对立即接受使用实际收益，原式 f30 使用 f07 的均值。
-- 只检查实际发生的接受分支，按 f13 扣减后的预算为零，未来计数为零。
-- 显式保留 f22 的最优安排和 f23 的非负预算延伸值，并证明其值必为零。
-- 无须将分析性比较添加为可行性约束，也无须以期望目标替代参考模型的计划目标。

open WholeReference
open scoped BigOperators

noncomputable section

abbrev p458Dim : Parameter := ⟨1, 1⟩

def p458Data : Input p458Dim where
  typeProb := fun _ => 1
  outcomeProb := fun _ _ => 1 / 2
  reward := fun _ k => if k.val = 0 then 1 else 3
  resource := 1
  probes := 0
  arrivals := fun _ => 1
  realized := [(0, 0)]

theorem p458SumJ (f : Public p458Dim → ℝ) :
    (∑ j, f j) = f 0 := by
  change (∑ j : Fin 1, f j) = f 0
  rw [Fin.sum_univ_one]

theorem p458SumK (f : Outcome p458Dim → ℝ) :
    (∑ k, f k) = f 0 + f 1 := by
  change (∑ k : Fin 2, f k) = f 0 + f 1
  rw [Fin.sum_univ_two]

theorem p458Mean :
    (∑ k, p458Data.outcomeProb 0 k * p458Data.reward 0 k) = 2 := by
  rw [p458SumK]
  change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 3 = 2
  norm_num

theorem p458Support :
    (∑ j, ∑ k, p458Data.typeProb j * p458Data.outcomeProb j k) = 1 ∧
    p458Data.typeProb 0 * p458Data.outcomeProb 0 0 = 1 / 2 ∧
    0 < p458Data.typeProb 0 * p458Data.outcomeProb 0 0 := by
  rw [p458SumJ, p458SumK]
  norm_num [p458Data]

theorem p458Accepted :
    (model p458Dim).accepts p458Data := by
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (1 : ℕ)
    exact Nat.zero_lt_succ 0
  · rw [p458SumJ]
    rfl
  · intro j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1
      norm_num
    · change (0 : ℝ) ≤ 1
      norm_num
    · intro k
      change (0 : ℝ) ≤ 1 / 2
      norm_num
    · rw [p458SumK]
      change (1 / 2 : ℝ) + 1 / 2 = 1
      norm_num
    · intro a c hac
      have hlt : a.val < c.val := hac
      have hc : c.val < 2 := c.isLt
      have ha : a.val = 0 := by omega
      have hn : c.val ≠ 0 := by omega
      change (if a.val = 0 then (1 : ℝ) else 3) <
        (if c.val = 0 then (1 : ℝ) else 3)
      rw [if_pos ha, if_neg hn]
      norm_num
    · change (0 : ℝ) < 3
      norm_num

-- 只含立即接受和立即拒绝的五类汇总安排。
def p458Vol (a r : ℝ) : Volumes p458Dim where
  direct := fun _ => a
  probe := fun _ => 0
  reject := fun _ => r
  hire := fun _ _ => 0
  decline := fun _ _ => 0

theorem p458VolFeasible (h : ℕ) (a r z : ℝ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hbal : a + r = z)
    (hcap : a ≤ (h : ℝ)) :
    feasibleLP p458Data h 0 (fun _ => z) (p458Vol a r) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p458SumJ, p458SumJ, p458SumK]
    change a + (0 + 0) ≤ (h : ℝ)
    simpa only [add_zero] using hcap
  · rw [p458SumJ]
    change (0 : ℝ) ≤ ((0 : ℕ) : ℝ)
    norm_num
  · intro j
    refine ⟨ha, le_rfl, hr, ?_, ?_⟩
    · change a + 0 + r = z
      rw [add_zero]
      exact hbal
    · intro k
      refine ⟨le_rfl, le_rfl, ?_⟩
      change (0 : ℝ) + 0 = p458Data.outcomeProb j k * 0
      rw [add_zero, mul_zero]

-- 从 f16、f19、f20、f21 推出零探测预算下所有探测后接受量为零。
-- 由 f17 得到任意可行安排的精确目标表达式。
theorem p458LPBound (h : ℕ) (z : Public p458Dim → ℝ)
    (x : Volumes p458Dim) (hx : feasibleLP p458Data h 0 z x) :
    x.direct 0 ≤ (h : ℝ) ∧ obj p458Data x = 2 * x.direct 0 := by
  obtain ⟨hresource, hprobe, hj⟩ := hx
  rw [p458SumJ, p458SumJ, p458SumK] at hresource
  rw [p458SumJ] at hprobe
  have hp : x.probe 0 = 0 := by
    apply le_antisymm
    · simpa only [Nat.cast_zero] using hprobe
    · exact (hj 0).2.1
  have hzero (k : Outcome p458Dim) : x.hire 0 k = 0 := by
    obtain ⟨ha, hd, he⟩ := (hj 0).2.2.2.2 k
    rw [hp, mul_zero] at he
    exact le_antisymm (by linarith only [hd, he]) ha
  constructor
  · rw [hzero 0, hzero 1, add_zero, add_zero] at hresource
    exact hresource
  · unfold obj
    rw [p458SumJ, p458SumJ, p458SumK, p458SumK, hzero 0, hzero 1]
    change (1 : ℝ) * 0 + 3 * 0 +
      (1 * (1 / 2) + 3 * (1 / 2)) * x.direct 0 = 2 * x.direct 0
    norm_num

def p458Solution (h : ℕ) : Volumes p458Dim :=
  p458Vol (h : ℝ) (1 - (h : ℝ))

theorem p458Best (h : ℕ) (hh : h ≤ 1) :
    best p458Data h 0 (fun _ => 1) (p458Solution h) := by
  have hle : (h : ℝ) ≤ 1 := by
    have hs : h = 0 ∨ h = 1 := by omega
    rcases hs with rfl | rfl <;> norm_num
  have hf : feasibleLP p458Data h 0 (fun _ => 1) (p458Solution h) := by
    exact p458VolFeasible h (h : ℝ) (1 - (h : ℝ)) 1
      (Nat.cast_nonneg h) (sub_nonneg.mpr hle) (by linarith) le_rfl
  refine ⟨hf, ?_⟩
  intro y hy
  obtain ⟨hdir, hobj⟩ := p458LPBound h _ y hy
  rw [hobj, (p458LPBound h _ _ hf).2]
  change 2 * y.direct 0 ≤ 2 * (h : ℝ)
  exact mul_le_mul_of_nonneg_left hdir (by norm_num)

def p458Choice (h : ℕ) : Choices p458Dim where
  first := fun _ => if h = 0 then .reject else .accept
  second := fun _ _ => false

def p458Decision : Decision p458Dim where
  toSubmission := {
    volume := p458Vol 1 0
    policy := fun _ h _ => p458Choice h
  }
  solution := fun _ h _ => p458Solution h

-- 验证参考模型要求的全部时期和预算坐标，包括零资源状态。
theorem p458Feasible :
    (model p458Dim).feasible p458Data p458Decision := by
  refine ⟨?_, ?_⟩
  · change feasibleLP p458Data 1 0 (fun _ => 1) (p458Vol 1 0)
    exact p458VolFeasible 1 1 0 1 (by norm_num) le_rfl
      (by norm_num) (by norm_num)
  · intro t h b ht htmax hh hb
    change t ≤ 1 at htmax
    change h ≤ 1 at hh
    change b ≤ 0 at hb
    have et : t = 1 := by omega
    have eb : b = 0 := by omega
    subst t
    subst b
    change policyRule p458Data p458Decision 1 h 0
    unfold policyRule
    refine ⟨?_, ?_⟩
    · change best p458Data h 0
        (fun _ => ((1 : ℕ) : ℝ) * 1) (p458Solution h)
      rw [Nat.cast_one, one_mul]
      exact p458Best h hh
    · intro j
      constructor
      · intro a
        change firstScore (p458Solution h) j a ≤
          firstScore (p458Solution h) j ((p458Choice h).first j)
        have hs : h = 0 ∨ h = 1 := by omega
        rcases hs with rfl | rfl <;> cases a <;>
          norm_num [firstScore, p458Solution, p458Vol, p458Choice]
      · intro hp
        change (if h = 0 then First.reject else First.accept) =
          First.probe at hp
        split at hp <;> cases hp

theorem p458Objective :
    (model p458Dim).value p458Data p458Decision = 2 := by
  have hf : feasibleLP p458Data 1 0 (fun _ => 1) (p458Vol 1 0) :=
    p458VolFeasible 1 1 0 1 (by norm_num) le_rfl
      (by norm_num) (by norm_num)
  change obj p458Data (p458Vol 1 0) = 2
  rw [(p458LPBound 1 _ _ hf).2]
  change (2 : ℝ) * 1 = 2
  exact mul_one _

def p458Plan : Plan p458Dim :=
  (model p458Dim).observe p458Data p458Decision

theorem p458Reachable :
    PlanGraph.Reachable (model p458Dim) p458Data p458Plan 2 := by
  exact ⟨p458Decision, p458Feasible, rfl, p458Objective⟩

theorem p458First :
    (p458Plan.policy 1 1 0).first 0 = First.accept := by
  rfl

theorem p458Collected :
    p458Plan.collected = some 1 := by
  change run p458Data p458Decision.policy [(0, 0)] 1 0 = some 1
  norm_num [run, p458Decision, p458Choice, p458Data]

theorem p458Benchmark :
    p458Plan.benchmark = 2 := by
  change offline p458Data [0] 1 0 = 2
  change max (0 : ℝ)
    (max ((∑ k, p458Data.outcomeProb 0 k * p458Data.reward 0 k) + 0) 0) = 2
  rw [p458Mean, add_zero]
  have h : (0 : ℝ) ≤ 2 := by norm_num
  rw [max_eq_left h, max_eq_right h]

-- 零预算且未来计数为零时，每一个可行后续安排的目标都等于零。
theorem p458TerminalObjective (y : Volumes p458Dim)
    (hy : feasibleLP p458Data 0 0 (fun _ => 0) y) :
    obj p458Data y = 0 := by
  obtain ⟨hdir, hobj⟩ := p458LPBound 0 _ y hy
  have hz : y.direct 0 = 0 := by
    apply le_antisymm
    · simpa only [Nat.cast_zero] using hdir
    · exact (hy.2.2 0).1
  rw [hobj, hz, mul_zero]

theorem p458TerminalBest :
    best p458Data 0 0 (fun _ => 0) (p458Vol 0 0) := by
  have hf : feasibleLP p458Data 0 0 (fun _ => 0) (p458Vol 0 0) :=
    p458VolFeasible 0 0 0 0 le_rfl le_rfl (by norm_num) (by norm_num)
  refine ⟨hf, ?_⟩
  intro y hy
  rw [p458TerminalObjective y hy, p458TerminalObjective _ hf]

theorem p458TerminalValue :
    lpValue p458Data 0 0 (fun _ => 0) = 0 := by
  let A : Set ℝ :=
    {v | ∃ y, feasibleLP p458Data 0 0 (fun _ => 0) y ∧
      obj p458Data y = v}
  change sSup A = 0
  have hmem : (0 : ℝ) ∈ A := by
    exact ⟨p458Vol 0 0, p458TerminalBest.1,
      p458TerminalObjective _ p458TerminalBest.1⟩
  have hbound : ∀ v ∈ A, v ≤ (0 : ℝ) := by
    intro v hv
    obtain ⟨y, hy, he⟩ := hv
    rw [← he, p458TerminalObjective y hy]
  apply le_antisymm
  · exact csSup_le ⟨0, hmem⟩ hbound
  · have hb : BddAbove A := ⟨0, fun v hv => hbound v hv⟩
    exact le_csSup hb hmem

-- 参考的公开第二阶段函数在实际接受分支使用已实现的低收益。
theorem p458Half :
    p458Plan.conditionalRelaxation [] 0 0 0 0 First.accept = 1 := by
  change halfValue p458Data [] 0 0 0 0 First.accept = 1
  change (1 : ℝ) +
    lpValue p458Data 0 0 (fun _ => ((0 : ℕ) : ℝ)) = 1
  simp only [Nat.cast_zero, p458TerminalValue, add_zero]

-- 原式接受分支的必要片段。
-- m 为 f07 的条件均值，y 为 f22 的某个最优后续安排，
-- e 为 f23 在非负预算处的延伸值。允许任意最优解及任意其他隐藏变量。
def p458F30 (u : Plan p458Dim) : Prop :=
  (u.policy 1 1 0).first 0 = First.accept →
  ∃ (m e : ℝ) (y : Volumes p458Dim),
    m = (∑ k, p458Data.outcomeProb 0 k * p458Data.reward 0 k) ∧
    best p458Data 0 0 (fun _ => 0) y ∧
    e = obj p458Data y ∧
    u.conditionalRelaxation [] 0 0 0 0 First.accept = m + e

theorem p458F30Forces (u : Plan p458Dim)
    (ha : (u.policy 1 1 0).first 0 = First.accept)
    (hf : p458F30 u) :
    u.conditionalRelaxation [] 0 0 0 0 First.accept = 2 := by
  obtain ⟨m, e, y, hm, hy, he, hu⟩ := hf ha
  rw [hu, hm, p458Mean, he, p458TerminalObjective y hy.1, add_zero]

-- 另一个独立的必要片段，适用于将 f14 的实际计入收益汇总为 collected 的解释。
-- a 为第一阶段动作，s 为可选第二阶段动作，none 表示没有第二阶段决策。
-- 保留 f14 的两个指示函数和隐藏的逐期收益，不对未发生的探测指定收益。
def p458F14 (u : Plan p458Dim) : Prop :=
  ∃ (a : First) (s : Option Bool) (m rho : ℝ),
    a = (u.policy 1 1 0).first 0 ∧
    s = (if a = First.probe then some ((u.policy 1 1 0).second 0 0)
      else none) ∧
    m = (∑ k, p458Data.outcomeProb 0 k * p458Data.reward 0 k) ∧
    rho = (if a = First.accept then (1 : ℝ) else 0) * m +
      (if a = First.probe ∧ s = some true then (1 : ℝ) else 0) *
        p458Data.reward 0 0 ∧
    u.collected = some rho

theorem p458F14Forces (u : Plan p458Dim)
    (ha : (u.policy 1 1 0).first 0 = First.accept)
    (hf : p458F14 u) :
    u.collected = some 2 := by
  obtain ⟨a, s, m, rho, hfirst, _, hm, hrho, hu⟩ := hf
  rw [hfirst, ha, hm, p458Mean] at hrho
  change rho = (1 : ℝ) * 2 + 0 * p458Data.reward 0 0 at hrho
  rw [one_mul, zero_mul, add_zero] at hrho
  rw [hu, hrho]

-- 两种必要片段分别排除整个公开计划，与私有提升的个数和形式无关。
theorem p458Exclusion :
    ¬ (p458F30 p458Plan ∨ p458F14 p458Plan) := by
  intro hf
  rcases hf with h30 | h14
  · have he := p458F30Forces p458Plan p458First h30
    rw [p458Half] at he
    norm_num at he
  · have he := p458F14Forces p458Plan p458First h14
    rw [p458Collected] at he
    have hfalse : (1 : ℝ) = 2 := Option.some.inj he
    norm_num at hfalse

theorem verified :
    (model p458Dim).accepts p458Data ∧
    0 < p458Data.typeProb 0 * p458Data.outcomeProb 0 0 ∧
    (model p458Dim).feasible p458Data p458Decision ∧
    (model p458Dim).value p458Data p458Decision = 2 ∧
    PlanGraph.Reachable (model p458Dim) p458Data p458Plan 2 ∧
    (p458Plan.policy 1 1 0).first 0 = First.accept ∧
    p458Plan.collected = some 1 ∧
    p458Plan.benchmark = 2 ∧
    p458Plan.conditionalRelaxation [] 0 0 0 0 First.accept = 1 ∧
    ∀ M : ModelJudge.Model (Input p458Dim) (Plan p458Dim) (Value p458Dim),
      (∀ x : M.Raw p458Data, M.feasible p458Data x →
        p458F30 (M.observe p458Data x) ∨
        p458F14 (M.observe p458Data x)) →
      (∀ v : Value p458Dim, ¬ PlanGraph.Reachable M p458Data p458Plan v) ∧
      ¬ PlanGraph.Equivalent (model p458Dim) M := by
  refine ⟨p458Accepted, p458Support.2.2, p458Feasible, p458Objective,
    p458Reachable, p458First, p458Collected, p458Benchmark, p458Half, ?_⟩
  intro M hfaithful
  have hn : ∀ v : Value p458Dim,
      ¬ PlanGraph.Reachable M p458Data p458Plan v := by
    intro v hv
    obtain ⟨x, hx, hobs, _⟩ := hv
    have hf := hfaithful x hx
    rw [hobs] at hf
    exact p458Exclusion hf
  refine ⟨hn, ?_⟩
  intro hequiv
  exact hn 2 ((hequiv.2 p458Data p458Accepted p458Plan 2).mp p458Reachable)

end
#check _root_.verified
#print axioms verified
