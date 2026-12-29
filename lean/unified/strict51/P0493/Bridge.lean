import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: data493 的两条路径共用五条路段，x、u、y、f 对应 built、units、active、flow；按二元成员求路段流量和修正时间，共享误差下逐路计算弱比较概率，公开方案 plan493 的最小化成本 PI 为 34。
-- ROWS: net_struct,data_range,range_law,eps_law,def_Theta,def_time,def_b2,def_link,def_perc,def_Pb,def_timing,con_lower_opt,con_shares,def_PI,def_lamW,obj
-- CAVEAT: 一般路网允许重复节点和纯汽油车，续航取正无穷，另列需求均值取 2，阈值取 3/2，设备上限取 1；零误差采用退化正态，原稿未给并列分摊规则，保留弱比较及归一化，仅在该合法输入特化必要行。

open scoped BigOperators

abbrev Residual493 :=
  ModelJudge.Model (Input par493) (Plan par493) ℝ

-- 路段成员由通行序列确定，同一路段在每条路径上只计一次。
open Classical in
def manuscriptLoad493 (f : Flow par493) (a : Arc par493) : ℝ :=
  ∑ c, ∑ r, if containsArc data493 r a then f r c else 0

-- 四次时间函数在给定展开点的二阶修正系数为 6κs²。
def manuscriptTime493 (f : Flow par493) (a : Arc par493) : ℝ :=
  let q := manuscriptLoad493 f a
  let κ := 3 * data493.free a / (20 * data493.capacity a ^ 4)
  let b₂ := 6 * κ * data493.center a ^ 2
  data493.free a + κ * q ^ 4 + b₂ * q

-- 唯一 OD、唯一类别。启用决策先于误差，故启用时条件事件为全集。
-- 两条路径的感知时间均使用同一个路段误差向量。
def manuscriptProb493 (x : Plan par493) (r : Route par493) : ℝ :=
  let b := sum493 (manuscriptTime493 x.flow)
  if x.active r 0 then
    (data493.errors {e | ∀ l : Route par493, l ≠ r →
      x.active l 0 = true →
      b r + sum493 e r ≤ b l + sum493 e l}).toReal
  else 0

-- 下层全局极小解必须属于 Θ；公开流量直接满足原稿的逐路份额等式。
-- 其余行及精确目标值由剩余模型保留。
def manuscriptRows493 (x : Plan par493) (_v : ℝ) : Prop :=
  routes data493 x x.flow ∧
  (∑ r, manuscriptProb493 x r) = 1 ∧
  ∀ r, x.flow r 0 =
    data493.demand (data493.market r) 0 * manuscriptProb493 x r

theorem manuscriptFragment493 (x : Plan par493) (v : ℝ)
    (h : manuscriptRows493 x v) : fragment493 x := by
  -- 将原稿路段流量展开为按类别汇总的 road，代入修正时间。
  have ht : ∀ a, manuscriptTime493 x.flow a =
      travel data493 x.flow a := by
    intro a
    rfl
  -- 路径时间为成员路段时间之和，比较事件恰为 event493。
  refine ⟨x.flow, manuscriptTime493 x.flow,
    sum493 (manuscriptTime493 x.flow), manuscriptProb493 x,
    rfl, ht, ?_, ?_, h.2.1, h.2.2⟩
  · intro r
    rfl
  · intro r
    rfl

def yourCandidate (m : Residual493) : Residual493 :=
  Bound.atInput m data493 manuscriptRows493

-- 任意守恒分流使五段流量均为 2，时间均为 17/5，下层目标恒定。
-- 参考提升成本为 5×2×17/5；原稿两路逐点并列，各概率为 1，
-- 因而每条启用路径均须流量 2，与公开方案各流量 1 矛盾。
theorem strictResult : ∀ m : Residual493,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par493)
      (yourCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2 (yourCandidate m)
  intro z hz
  exact manuscriptFragment493 (m.observe data493 z) (m.value data493 z)
    (Bound.rowHolds m data493 manuscriptRows493 z hz)

end
#print axioms strictResult
