import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: net_struct, data_range, eps_law, def_Theta, def_time, def_b2, def_link, def_perc, def_Z_cancel, def_Pb, con_lower_opt, con_shares, def_PI, obj
-- CLAIM: 四节点、五路段、一个 OD、一个汽油车类别、两条路径，需求为 2。
-- 两条路径均启用且各分配流量 1，参考模型接受该输入并取得规划目标值 34。
-- 冻结式 def_Pb 的弱不等式使两条路径各自的选择概率均为 1，
-- 故 con_shares 要求每条启用路径的流量为 2，排除该公开方案的一切提升。
-- LINK: 两路径分别按 0→1→0→2→0→3 和 0→2→0→1→0→3 通行，
-- 顺序不同但二元路段成员完全相同。一般路网的 net_struct 允许这种通行序列，
-- 本例属于公开一般输入域，不使用有向环特例。所有路段长度、自由时间、容量均为 1，
-- 展开点为 0，φ=0，误差联合分布为零向量的点质量，α=1/2，M=2，m=1。
-- 汽油车续航取正无穷，另列需求均值取 2，独立距离阈值可取 3/2，无电动车。
-- 以下将路径平均流量、修正时间、路径时间及概率作为存在量保留，直接形式化必要片段。
-- 结论对所有满足该片段的完整模型成立，不要求其私有变量类型与参考模型相同。
-- 不依赖缺失的阈值字段，也不修改原式的并列最短路径概率规则。

open WholeReference MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 800000

abbrev par493 : Parameter :=
  ⟨4, 5, 1, 1, 2, fun _ => 5⟩

def edge493 (a : Fin 5) : Fin 4 × Fin 4 :=
  if a = 0 then (0, 1)
  else if a = 1 then (1, 0)
  else if a = 2 then (0, 2)
  else if a = 3 then (2, 0)
  else (0, 3)

def link493 (r : Fin 2) (i : Fin 5) : Fin 5 :=
  if r = 0 then i
  else if i = 0 then 2
  else if i = 1 then 3
  else if i = 2 then 0
  else if i = 3 then 1
  else 4

def point493 (r : Fin 2) (i : Fin 6) : Fin 4 :=
  if i = 1 then (if r = 0 then 1 else 2)
  else if i = 3 then (if r = 0 then 2 else 1)
  else if i = 5 then 3
  else 0

def data493 : Input par493 where
  edge := edge493
  od := fun _ => (0, 3)
  market := fun _ => 0
  point := point493
  link := link493
  length := fun _ => 1
  free := fun _ => 1
  capacity := fun _ => 1
  center := fun _ => 0
  electric := fun _ => false
  risk := fun _ _ => 0
  demand := fun _ _ => 2
  mu := fun _ => 1
  siteCost := fun _ => 1
  equipment := fun _ => 1
  limit := fun _ => 1
  alpha := 1 / 2
  maxFlow := 2
  valueTime := 1
  coCost := 0
  phi := 0
  errors := Measure.dirac (fun _ => 0)

def plan493 : Plan par493 where
  built := fun _ => false
  units := fun _ => 0
  active := fun _ _ => true
  flow := fun _ _ => 1

def lift493 : Decision par493 where
  toPlan := plan493
  charge := fun _ _ _ => 0

-- 两条路径的通行顺序确实不同。
theorem distinct493 :
    data493.link 0 0 ≠ data493.link 1 0 := by
  change link493 0 0 ≠ link493 1 0
  decide

-- 五个路段恰好都属于每条路径。
theorem common493 :
    ∀ (r : Route par493) (a : Arc par493),
      containsArc data493 r a := by
  change ∀ (r : Fin 2) (a : Fin 5), ∃ i : Fin 5, link493 r i = a
  decide

theorem mass493 : data493.errors Set.univ = 1 := by
  simp [data493, Measure.dirac_apply]

theorem unitReal493 : (1 : ℝ≥0∞).toReal = (1 : ℝ) := by
  rfl

-- 验证参考输入所要求的全部联合分布函数等式。
theorem cdf493 (t : Arc par493 → ℝ) :
    data493.errors {e | ∀ a, e a ≤ t a} =
      ∏ a, gaussian (data493.phi * data493.free a) (t a) := by
  let z : Arc par493 → ℝ := fun _ => 0
  let B : Set (Arc par493 → ℝ) := {e | ∀ a, e a ≤ t a}
  change Measure.dirac z B = ∏ a, gaussian (0 * 1) (t a)
  rw [Measure.dirac_apply]
  by_cases h : ∀ a, 0 ≤ t a
  · have hz : z ∈ B := h
    rw [Set.indicator_of_mem hz]
    change (1 : ℝ≥0∞) = _
    symm
    apply Finset.prod_eq_one
    intro a _
    simp [gaussian, h a]
  · have hz : z ∉ B := h
    rw [Set.indicator_of_not_mem hz]
    symm
    obtain ⟨a, ha⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [gaussian, ha]

theorem accepts493 : (model par493).accepts data493 := by
  change domain data493
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, mass493, cdf493⟩
  · change ∀ r : Fin 2, 0 < (5 : ℕ) ∧
      (point493 r 0, point493 r (Fin.last 5)) =
        ((0, 3) : Fin 4 × Fin 4) ∧
      ∀ i : Fin 5, edge493 (link493 r i) =
        (point493 r i.castSucc, point493 r i.succ)
    decide
  · intro a
    norm_num [data493]
  · intro n
    norm_num [data493]
  · intro w c
    refine ⟨by norm_num [data493], 0, ?_⟩
    change (0 : Fin 1) = w
    exact Subsingleton.elim _ _
  · intro c hc
    simp [data493] at hc
  · norm_num [data493]
  · norm_num [data493]
  · norm_num [data493]
  · norm_num [data493]

theorem routes493 : routes data493 plan493 plan493.flow := by
  constructor
  · intro r c
    norm_num [data493, plan493]
  · intro w c
    have hw : (0 : OD par493) = w := Subsingleton.elim _ _
    change (∑ _r : Fin 2,
      if (0 : OD par493) = w then (1 : ℝ) else 0) = 2
    subst w
    norm_num [Finset.sum_const, nsmul_eq_mul]

-- 对任意满足守恒的竞争流量，各路段的类别流量都是需求总量。
theorem road493 (f : Flow par493) (hf : routes data493 plan493 f)
    (a : Arc par493) (c : Kind par493) :
    road data493 f a c = 2 := by
  have h := hf.2 0 c
  change (∑ r : Route par493,
    if (0 : OD par493) = 0 then f r c else 0) = 2 at h
  simpa [road, common493] using h

theorem total493 (f : Flow par493) (hf : routes data493 plan493 f)
    (a : Arc par493) :
    (∑ c, road data493 f a c) = 2 := by
  simp only [road493 f hf]
  change (∑ _c : Fin 1, (2 : ℝ)) = 2
  simp [Finset.sum_const]

theorem travel493 (f : Flow par493) (hf : routes data493 plan493 f)
    (a : Arc par493) :
    travel data493 f a = 17 / 5 := by
  simp only [travel, total493 f hf]
  norm_num [data493]

-- 所有可行竞争流量的感知时间函数逐点相同，故下层目标完全相同。
theorem lower493 (f : Flow par493) (hf : routes data493 plan493 f) :
    lower data493 plan493.flow = lower data493 f := by
  have hp : perceived data493 plan493.flow = perceived data493 f := by
    funext e r
    simp only [perceived, travel493 _ routes493, travel493 _ hf]
  have hc : cheapest data493 plan493.flow = cheapest data493 f := by
    funext w e
    unfold cheapest
    rw [hp]
  unfold lower
  rw [hc]

theorem inflow493 (n : Node par493) :
    inflow data493 lift493 n = 0 := by
  simp [inflow, data493]

theorem station493 (n : Node par493) :
    station data493 lift493 n = 0 := by
  simp [station, inflow493]

theorem feasible493 :
    (model par493).feasible data493 lift493 := by
  change design data493 plan493 ∧
    routes data493 plan493 plan493.flow ∧
    (∀ f, routes data493 plan493 f →
      lower data493 plan493.flow ≤ lower data493 f) ∧
    backward data493 lift493 ∧ stable data493 lift493
  refine ⟨⟨?_, ?_⟩, routes493, ?_, ?_, ?_⟩
  · intro n
    simp [installs, plan493]
  · intro r c hc
    simp [data493] at hc
  · intro f hf
    exact le_of_eq (lower493 f hf)
  · intro r c hc
    simp [data493] at hc
  · intro n
    left
    exact inflow493 n

-- 五个路段，每段流量 2、时间 17/5，建站和充电成本均为零。
theorem value493 :
    (model par493).value data493 lift493 = 34 := by
  change expense data493 lift493 = 34
  have ht : ∀ a, travel data493 lift493.flow a = 17 / 5 :=
    travel493 _ routes493
  have hq : ∀ a, (∑ c, road data493 lift493.flow a c) = 2 :=
    total493 _ routes493
  simp only [expense, station493, ht, hq]
  norm_num [data493, lift493, plan493, Arc, par493,
    Finset.sum_const, nsmul_eq_mul]

-- 冻结式 def_link 与 def_perc 的二元成员求和。
open Classical in
def sum493 (z : Arc par493 → ℝ) (r : Route par493) : ℝ :=
  ∑ a, if containsArc data493 r a then z a else 0

-- 冻结式 def_Pb 的比较事件，逐字保留弱不等式和启用条件。
def event493 (x : Plan par493) (b : Route par493 → ℝ)
    (r : Route par493) : Set (Arc par493 → ℝ) :=
  {e | ∀ l : Route par493, l ≠ r → x.active l 0 = true →
    b r + sum493 e r ≤ b l + sum493 e l}

-- 本例只有一个 OD 和一个类别。规划先于误差实现，
-- 因而已启用时条件事件为全集，条件概率即下列事件的概率。
-- travel 正是冻结式 def_time、def_b2、def_link 的路段时间公式。
def fragment493 (x : Plan par493) : Prop :=
  ∃ (f : Flow par493) (t : Arc par493 → ℝ)
      (b pr : Route par493 → ℝ),
    f = x.flow ∧
    (∀ a, t a = travel data493 f a) ∧
    (∀ r, b r = sum493 t r) ∧
    (∀ r, pr r =
      if x.active r 0 then
        (data493.errors (event493 x b r)).toReal
      else 0) ∧
    (∑ r, pr r) = 1 ∧
    (∀ r, f r 0 = data493.demand (data493.market r) 0 * pr r)

-- 共享的路段集合使每一个误差实现下的感知时间都相等。
theorem eventFull493 (x : Plan par493)
    (t : Arc par493 → ℝ) (b : Route par493 → ℝ)
    (hb : ∀ r, b r = sum493 t r) (r : Route par493) :
    event493 x b r = Set.univ := by
  apply Set.ext
  intro e
  constructor
  · intro _
    exact Set.mem_univ e
  · intro _ l _ _
    simp [hb, sum493, common493]

-- 从存在量定义推导公开流量限制，不预设任何并列分流规则。
theorem share493 (x : Plan par493) (hx : fragment493 x)
    (r : Route par493) (ha : x.active r 0 = true) :
    x.flow r 0 = 2 := by
  obtain ⟨f, t, b, pr, hf, _, hb, hp, _, hs⟩ := hx
  have hp1 : pr r = 1 := by
    rw [hp r, if_pos ha, eventFull493 x t b hb r, mass493,
      unitReal493]
  rw [← hf, hs r, hp1]
  norm_num [data493]

-- 原式的归一化条件本身还排除了同时启用两条路径的任何方案。
theorem noBoth493 (x : Plan par493) (hx : fragment493 x)
    (h₀ : x.active 0 0 = true) (h₁ : x.active 1 0 = true) :
    False := by
  obtain ⟨_, t, b, pr, _, _, hb, hp, hn, _⟩ := hx
  have hp₀ : pr 0 = 1 := by
    rw [hp 0, if_pos h₀, eventFull493 x t b hb 0, mass493,
      unitReal493]
  have hp₁ : pr 1 = 1 := by
    rw [hp 1, if_pos h₁, eventFull493 x t b hb 1, mass493,
      unitReal493]
  change (∑ r : Fin 2, pr r) = 1 at hn
  rw [Fin.sum_univ_two, hp₀, hp₁] at hn
  norm_num at hn

theorem excluded493 : ¬ fragment493 plan493 := by
  intro h
  have he := share493 plan493 h 0 rfl
  norm_num [plan493] at he

theorem verified :
    (model par493).accepts data493 ∧
    PlanGraph.Reachable (model par493) data493 plan493 34 ∧
    ∀ m : ModelJudge.Model (Input par493) (Plan par493) ℝ,
      (∀ z : m.Raw data493, m.feasible data493 z →
        fragment493 (m.observe data493 z)) →
      ¬ PlanGraph.Equivalent (model par493) m := by
  have hr : PlanGraph.Reachable (model par493) data493 plan493 34 :=
    ⟨lift493, feasible493, rfl, value493⟩
  refine ⟨accepts493, hr, ?_⟩
  intro m hm he
  obtain ⟨z, hz, ho, _⟩ :=
    (he.2 data493 accepts493 plan493 34).mp hr
  have h := hm z hz
  rw [ho] at h
  exact excluded493 h

end
#check _root_.verified
#print axioms verified
