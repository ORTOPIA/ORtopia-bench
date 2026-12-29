import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: d_ox, d_ex, d_na, d_nta, d_bt, d_ntb, d_lfb, c_bt, c_on, d_fl, d_lp, d_lb, o_z
-- CLAIM: 三站、每方向一班短交路、单情景零需求、无接续、零上客时，参考图包含目标值 2 的公开方案。
-- 原式的必要片段对同一公开方案强制目标值为 4/3。因此所有满足该片段的模型均与参考模型不等价。
-- LINK: 原式 d_lp、d_lb 的站点求和从 o(x) 到 e(x)-1，本例每班仅计第一站；
-- 参考 score 对每班计走廊全部非末站，故每班另计一次单位低载客率惩罚。
-- 取两方向本地短交路均为 [1,2]，物理站序分别为 A,B,C 和 C,B,A，全部车站设车场。
-- 两方向容量、间隔界、车底上限分别相同，窗口均为 [1,1]，其余数据见下，属于原公开输入域。
-- 片段保留上客前后在车人数、合格候车总量等隐藏量，甚至放宽合格候车总量的定义；
-- 仅用首站的原式和目标定义排除所有可能的隐藏提升，不依赖其他队列公式的未定义分支。

open WholeReference
open scoped BigOperators

noncomputable section

abbrev p158Param : Parameter :=
  ⟨1, fun _ => 1, 1, 1⟩

def p158Input : Input p158Param where
  shortStart := fun _ => 0
  shortEnd := fun _ => 1
  depot := fun _ _ => true
  run := fun _ _ => 1
  stop := fun _ _ => 0
  lowStart := fun _ _ => 1
  highStart := fun _ _ => 1
  minHeadway := 1
  maxHeadway := 1
  minTurn := 0
  maxTurn := 1
  fleet := 2
  capacity := 1
  probability := fun _ => 1
  beginPeriod := fun _ => 0
  endPeriod := fun _ => 1
  rate := fun _ _ _ _ _ => 0
  sensitivity := 0
  transferScale := 0
  highLoad := 1
  lowLoad := 1
  underuse := 1
  weight := fun _ => 1
  scale := fun _ => 1

def p158Plan : Plan p158Param where
  start := fun _ _ => 1
  short := fun _ _ => true
  turn := fun _ _ _ _ => false
  board := fun _ _ _ _ _ _ => 0

def p158Decision : Decision p158Param where
  toPlan := p158Plan
  queue := fun _ _ _ _ _ _ => 0
  afterBoard := fun _ _ _ _ _ => 0
  physicalStart := fun _ _ => 0
  physicalEnd := fun _ _ => 1
  terminalQueue := fun _ _ _ _ _ => 0

theorem p158Accepts :
    (model p158Param).accepts p158Input := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact zero_lt_one
  · intro a
    change (0 : Fin 3) < 1
    decide
  · intro v
    exact zero_lt_one
  · intro w
    exact zero_le_one
  · change (∑ _w : Fin 1, (1 : ℝ)) = 1
    norm_num [Fin.sum_univ_succ]
  · intro c
    exact one_ne_zero
  · change (∑ _c : Fin 3, (1 : ℝ)) ≠ 0
    norm_num [Fin.sum_univ_succ]

theorem p158Fleet :
    trainsNeeded p158Plan = 2 := by
  norm_num [trainsNeeded, p158Plan, p158Param, Dir, Train, bit,
    Fin.sum_univ_succ]

theorem p158Rail :
    rail p158Input p158Plan := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a k
    exact ⟨le_rfl, le_rfl⟩
  · intro a i j s h
    have hj : j.val < 1 := j.isLt
    rw [← h] at hj
    exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj)).elim
  · intro a k
    simp [p158Plan, bit]
  · intro a b i j h
    simp [p158Plan] at h
  · rw [p158Fleet]
    norm_num [p158Input]

theorem p158Flow (w : Scenario p158Param) (a : Dir)
    (k : Train p158Param a) (s : Station p158Param) :
    passengerFlow p158Input p158Decision w a k s := by
  refine ⟨?_, ?_, ?_⟩
  · intro j c
    simp [newDemand, transfers, beforeAlight, prior, p158Decision,
      p158Plan, p158Input]
  · intro j
    simp [continuing, transfers, beforeAlight, prior, p158Decision,
      p158Plan]
  · simp [boarding, demandAt, continuing, transfers, beforeAlight,
      prior, p158Decision, p158Plan, p158Input,
      min_eq_right (show (0 : ℝ) ≤ 1 from zero_le_one)]

theorem p158Feasible :
    (model p158Param).feasible p158Input p158Decision := by
  refine ⟨p158Rail, ?_, p158Flow, ?_⟩
  · intro a k
    simp [p158Decision, p158Plan, p158Input]
  · intro w a s j c
    simp [terminalDemand, p158Decision, p158Plan, p158Input, p158Param]

theorem p158Penalty :
    max (0 : ℝ) (0 - 1) + 1 * max (0 : ℝ) (1 - 0) = 1 := by
  rw [max_eq_left (show (0 : ℝ) - 1 ≤ 0 by norm_num),
      max_eq_right (show (0 : ℝ) ≤ 1 - 0 by norm_num)]
  norm_num

theorem p158StationCount :
    (∑ s : Station p158Param,
      if s ≠ last p158Param then (1 : ℝ) else 0) = 2 := by
  calc
    _ = ∑ s : Station p158Param,
        ((1 : ℝ) - (if s = last p158Param then 1 else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro s _
          by_cases h : s = last p158Param <;> simp [h]
    _ = 2 := by
          rw [Finset.sum_sub_distrib]
          have hone :
              (∑ s : Station p158Param,
                if s = last p158Param then (1 : ℝ) else 0) = 1 := by
            simp
          rw [hone]
          change (∑ _s : Fin 3, (1 : ℝ)) - 1 = 2
          norm_num [Fin.sum_univ_succ]

theorem p158Score (w : Scenario p158Param) :
    score p158Input p158Decision w = 2 := by
  have hqueue :
      (∑ a : Dir, ∑ k : Train p158Param a, ∑ s : Station p158Param,
        if s ≠ last p158Param then
          demandAt p158Input p158Decision w a k s -
            boarding p158Decision.toPlan w a k s
        else 0) = 0 := by
    simp [demandAt, boarding, p158Decision, p158Plan]
  have hrate (a : Dir) (k : Train p158Param a)
      (s : Station p158Param) :
      (∑ j, p158Decision.afterBoard w a k s j) /
        p158Input.capacity = 0 := by
    simp [p158Decision]
  have hpen :
      max (0 : ℝ) (0 - p158Input.highLoad) +
        p158Input.underuse * max 0 (p158Input.lowLoad - 0) = 1 :=
    p158Penalty
  have hfleet : trainsNeeded p158Decision.toPlan = 2 :=
    p158Fleet
  simp only [score, hqueue, hrate, hpen, p158StationCount, hfleet]
  norm_num [p158Input, p158Param, Dir, Train, Fin.sum_univ_succ]

theorem p158Reachable :
    PlanGraph.Reachable (model p158Param) p158Input p158Plan 2 := by
  refine ⟨p158Decision, p158Feasible, rfl, ?_⟩
  change (∑ w : Scenario p158Param,
    p158Input.probability w * score p158Input p158Decision w) = 2
  simp only [p158Score]
  change (∑ _w : Fin 1, (1 : ℝ) * 2) = 2
  norm_num [Fin.sum_univ_succ]

-- 原式在固定输入及两班均为短交路时的必要片段。
-- Lean 的站号 0、1、2 对应原式的 1、2、3。
-- d_ox、d_ex 给出 o(x)=1、e(x)=2，故 d_lp、d_lb 各方向恰有一个求和项。
-- pre、post 是该项各目的地的上下客状态，nm、np 是相应总人数。
-- e 暂作任意隐藏实数，因而没有暗中补充 d_eq 或队列约束。
def p158Fragment (q : Plan p158Param) (z : ℝ) : Prop :=
  (∀ a : Dir, q.short a 0 = true) →
  ∃ (pre post : Dir → Station p158Param → ℝ)
    (nm np ell b e : Dir → ℝ) (f lp lb : ℝ),
    -- d_na 在始端的分支
    (∀ a j, pre a j = 0) ∧
    -- d_nta
    (∀ a, nm a = ∑ j, pre a j) ∧
    -- c_on
    (∀ a j, post a j = pre a j +
      ∑ c : WholeReference.Class, q.board 0 a 0 0 j c) ∧
    -- d_ntb、d_lfb，容量为 1
    (∀ a, np a = ∑ j, post a j) ∧
    (∀ a, ell a = np a / 1) ∧
    -- d_bt、c_bt
    (∀ a, b a = ∑ c : WholeReference.Class,
      ∑ j : Station p158Param, q.board 0 a 0 0 j c) ∧
    (∀ a, b a = min (1 - nm a) (e a)) ∧
    -- d_fl，每方向仅一班，接续仅跨方向
    f = (1 + 1 : ℝ) -
      (bit (q.turn 0 1 0 0) + bit (q.turn 1 0 0 0)) ∧
    -- d_lp、d_lb，严格保留原式以交路末端为界的求和范围
    lp = (∑ a : Dir,
      (max 0 (ell a - 1) + 1 * max 0 (1 - ell a))) ∧
    lb = (∑ a : Dir, (e a - b a)) ∧
    -- o_z，唯一情景概率为 1，全部权重和归一化数值为 1
    z = 1 * (((1 / 1) * lp + (1 / 1) * lb + (1 / 1) * f) /
      (1 + 1 + 1))

theorem p158ForcedValue (z : ℝ)
    (h : p158Fragment p158Plan z) :
    z = 4 / 3 := by
  obtain ⟨pre, post, nm, np, ell, b, e, f, lp, lb,
    hpre, hnm, hpost, hnp, hell, hb, hmin, hf, hlp, hlb, hz⟩ :=
    h (fun _ => rfl)
  have hnm0 (a : Dir) : nm a = 0 := by
    rw [hnm a]
    simp [hpre]
  have hb0 (a : Dir) : b a = 0 := by
    rw [hb a]
    simp [p158Plan]
  have he0 (a : Dir) : e a = 0 := by
    have hm := hmin a
    rw [hb0 a, hnm0 a, sub_zero] at hm
    rcases le_total (e a) 1 with hle | hle
    · rw [min_eq_right hle] at hm
      exact hm.symm
    · rw [min_eq_left hle] at hm
      exact (zero_ne_one hm).elim
  have hpost0 (a : Dir) (j : Station p158Param) :
      post a j = 0 := by
    rw [hpost a j, hpre a j]
    simp [p158Plan]
  have hell0 (a : Dir) : ell a = 0 := by
    rw [hell a, hnp a]
    simp [hpost0]
  have hf2 : f = 2 := by
    rw [hf]
    norm_num [p158Plan, bit]
  have hlp2 : lp = 2 := by
    rw [hlp]
    simp only [hell0, p158Penalty]
    norm_num [Dir, Fin.sum_univ_succ]
  have hlb0 : lb = 0 := by
    rw [hlb]
    simp [he0, hb0]
  rw [hz, hlp2, hlb0, hf2]
  norm_num

-- 任意原模型的隐藏决策类型均可，只要求每个可行提升满足上述原式片段。
-- 参考图中的同一公开方案及其精确目标值不能由任何这样的提升实现。
theorem verified :
    ∀ m : ModelJudge.Model
      (Input p158Param) (Plan p158Param) (Value p158Param),
    (∀ x : m.Raw p158Input, m.feasible p158Input x →
      p158Fragment (m.observe p158Input x) (m.value p158Input x)) →
    ¬ PlanGraph.Equivalent (model p158Param) m := by
  intro m hfaithful hequiv
  obtain ⟨x, hx, hp, hv⟩ :=
    (hequiv.2 p158Input p158Accepts p158Plan 2).mp p158Reachable
  have hfrag := hfaithful x hx
  rw [hp, hv] at hfrag
  have hbad := p158ForcedValue 2 hfrag
  norm_num at hbad

end
#check _root_.verified
#print axioms verified
