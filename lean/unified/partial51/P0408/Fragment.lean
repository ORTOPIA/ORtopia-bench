import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: graph
-- IDS: def_sigma, def_F, def_attr, def_time, def_N, con_execute, con_release, con_location, con_park, obj
-- CLAIM: 六站、一项载货任务、一架无人机。载货从站0到站1，唯一空载从站1到站2。
-- 两段距离及装卸时长均为零，站1容量为零。参考模型接受该输入，并实现此计划及目标值0。
-- 原式的停车上界迫使空载准备时刻不晚于载货准备时刻，因而空载成为载货的最大准备时刻前驱，
-- con_location 第二个蕴含却要求站2等于站0。任何保留所述原式片段的模型均与参考模型不等价。
-- LINK: 本例属于公开输入域，任务起终点不同，速度为1，容量不小于初始数，距离与装卸时长允许为零。
-- 直接按 def_F、def_sigma 构造带编号的飞行及无人机集合，保留隐藏分配和准备时刻的存在量词。
-- def_attr 中未绑定的 t 保留为任务参数。这里只有一个任务，且距离表恒为零，故不依赖其取法。
-- 只抽取 con_location 的第二个蕴含及 con_park 的上界，最大值以属于前驱集且支配全部前驱表示。
-- 不附加串行核验条件，并排除该公开计划的全部原式提升。

open WholeReference
open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 1200000

abbrev par408 : Parameter := ⟨6, 1, 1⟩

abbrev Site408 := Fin par408.sites

def data408 : Input par408 where
  origin := fun _ => 0
  destination := fun _ => 1
  release := fun _ => 0
  home := fun _ => 0
  initial := fun v => if 0 = v then 1 else 0
  capacity := fun v => if 1 = v then 0 else 1
  distance := fun _ _ => 0
  loadTime := 0
  speed := 1

def plan408 : Plan par408 :=
  fun i j => if 1 = i ∧ 2 = j then 1 else 0

def loaded408 : Flight par408 :=
  ⟨some 0, 0, 1, 0⟩

def empty408 : Flight par408 :=
  ⟨none, 1, 2, 0⟩

def raw408 : Raw par408 :=
  ⟨plan408, fun _ => [loaded408, empty408]⟩

theorem sites408 (v : Site408) :
    (0 = v ∧ 1 ≠ v ∧ 2 ≠ v) ∨
    (0 ≠ v ∧ 1 = v ∧ 2 ≠ v) ∨
    (0 ≠ v ∧ 1 ≠ v ∧ 2 = v) ∨
    (0 ≠ v ∧ 1 ≠ v ∧ 2 ≠ v) := by
  by_cases h0 : (0 : Site408) = v
  · subst v
    exact Or.inl (by decide)
  by_cases h1 : (1 : Site408) = v
  · subst v
    exact Or.inr (Or.inl (by decide))
  by_cases h2 : (2 : Site408) = v
  · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))

theorem oneSum408 (f : Drone par408 → ℕ) :
    (∑ k, f k) = f 0 := by
  rw [Finset.sum_eq_single (0 : Drone par408)]
  · intro k _ hk
    exact (hk (Subsingleton.elim k 0)).elim
  · simp

theorem taskCount408 (P : WholeReference.Task par408 → Prop) :
    countTasks (p := par408) P = (if P 0 then 1 else 0) := by
  exact oneSum408 (fun k => if P k then 1 else 0)

theorem flightCount408 (P : Flight par408 → Prop) :
    countFlights raw408 P =
      (if P loaded408 then 1 else 0) +
      (if P empty408 then 1 else 0) := by
  unfold countFlights
  rw [oneSum408]
  by_cases hl : P loaded408 <;> by_cases he : P empty408 <;>
    simp [raw408, List.filter_cons, hl, he]

theorem outgoing408 (v : Site408) :
    (∑ j, (plan408 v j : ℤ)) = (plan408 v 2 : ℤ) := by
  rw [Finset.sum_eq_single (2 : Site408)]
  · intro j _ hj
    simp [plan408, Ne.symm hj]
  · simp

theorem incoming408 (v : Site408) :
    (∑ i, (plan408 i v : ℤ)) = (plan408 1 v : ℤ) := by
  rw [Finset.sum_eq_single (1 : Site408)]
  · intro i _ hi
    simp [plan408, Ne.symm hi]
  · simp

theorem publicTask408 :
    par408.sites = 6 ∧
    (∀ h : WholeReference.Task par408,
      data408.origin h ≠ data408.destination h ∧
      0 ≤ data408.release h) := by
  refine ⟨rfl, ?_⟩
  intro h
  constructor
  · change (0 : Site408) ≠ 1
    decide
  · exact le_rfl

theorem accepted408 : (model par408).accepts data408 := by
  refine ⟨by norm_num [data408], by norm_num [data408], ?_, ?_⟩
  · intro i j
    exact le_rfl
  · intro v
    constructor
    · by_cases hv : (0 : Site408) = v
      · subst v
        decide
      · simp [data408, hv]
    · exact oneSum408 (fun k => if data408.home k = v then 1 else 0)

theorem feasible408 : feasible data408 raw408 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hout :
        (∑ j, (raw408.empty v j : ℤ)) = (plan408 v 2 : ℤ) :=
      outgoing408 v
    have hin :
        (∑ i, (raw408.empty i v : ℤ)) = (plan408 1 v : ℤ) :=
      incoming408 v
    unfold finalStock
    rw [hout, hin, taskCount408, taskCount408]
    rcases sites408 v with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · subst v
      norm_num [data408, raw408, plan408, h1, h2]
    · subst v
      norm_num [data408, raw408, plan408, h0, h2]
    · subst v
      norm_num [data408, raw408, plan408, h0, h1]
    · norm_num [data408, raw408, plan408, h0, h1, h2]
  · intro W _ hzero ht hc
    obtain ⟨h, hh⟩ := ht
    have ho := hzero _ (hh.elim id (hc h).mpr)
    simp [data408] at ho
  · intro k
    have h12 : (1 : Site408) ≠ 2 := by decide
    norm_num [raw408, loaded408, empty408, data408, legalSchedule,
      arrive, depart, handle, h12]
  · intro h
    have hh : h = 0 := Subsingleton.elim _ _
    subst h
    rw [flightCount408]
    norm_num [loaded408, empty408]
  · intro i j
    rw [flightCount408]
    by_cases hi : (1 : Site408) = i <;>
      by_cases hj : (2 : Site408) = j <;>
      simp [loaded408, empty408, raw408, plan408, hi, hj]
  · intro v t
    unfold parked
    rw [flightCount408, flightCount408]
    rcases sites408 v with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · subst v
      by_cases ht : (0 : ℝ) ≤ t <;>
        norm_num [loaded408, empty408, data408, arrive, depart, handle,
          h1, h2, ht]
    · subst v
      by_cases ht : (0 : ℝ) ≤ t <;>
        norm_num [loaded408, empty408, data408, arrive, depart, handle,
          h0, h2, ht]
    · subst v
      by_cases ht : (0 : ℝ) ≤ t <;>
        norm_num [loaded408, empty408, data408, arrive, depart, handle,
          h0, h1, ht]
    · by_cases ht : (0 : ℝ) ≤ t <;>
        norm_num [loaded408, empty408, data408, arrive, depart, handle,
          h0, h1, h2, ht]

theorem value408 : (model par408).value data408 raw408 = 0 := by
  change (∑ i, ∑ j, data408.distance i j * (raw408.empty i j : ℝ)) = 0
  simp [data408]

theorem reachable408 :
    PlanGraph.Reachable (model par408) data408 plan408 0 := by
  exact ⟨raw408, feasible408, rfl, value408⟩

-- 原式 def_sigma 的个体集合，编号从1开始。

abbrev Vehicle408 :=
  {u : Site408 × ℕ //
    1 ≤ u.2 ∧ u.2 ≤ data408.initial u.1}

def soleVehicle408 : Vehicle408 :=
  ⟨(0, 1), by decide⟩

theorem vehicleUnique408 (u : Vehicle408) :
    u = soleVehicle408 := by
  rcases u with ⟨⟨i, k⟩, hk, hu⟩
  change 1 ≤ k at hk
  change k ≤ (if (0 : Site408) = i then 1 else 0) at hu
  by_cases hi : (0 : Site408) = i
  · have hb : k ≤ 1 := by
      simpa only [if_pos hi] using hu
    have he : k = 1 := Nat.le_antisymm hb hk
    subst i
    subst k
    rfl
  · have hb : k ≤ 0 := by
      simpa only [if_neg hi] using hu
    exact ((by decide : ¬ (1 : ℕ) ≤ 0) (Nat.le_trans hk hb)).elim

-- 原式 def_F 的不交并，空载副本保留有向站点对及其正整数编号。

abbrev Copy408 (q : Plan par408) :=
  {e : Site408 × Site408 × ℕ //
    e.1 ≠ e.2.1 ∧ 1 ≤ e.2.2 ∧ e.2.2 ≤ q e.1 e.2.1}

abbrev Leg408 (q : Plan par408) :=
  Sum (WholeReference.Task par408) (Copy408 q)

def soleCopy408 : Copy408 plan408 :=
  ⟨(1, 2, 1), by decide⟩

def cargo408 : Leg408 plan408 :=
  Sum.inl 0

def ferry408 : Leg408 plan408 :=
  Sum.inr soleCopy408

theorem copyUnique408 (e : Copy408 plan408) :
    e = soleCopy408 := by
  rcases e with ⟨⟨i, j, k⟩, _, hk, hu⟩
  change 1 ≤ k at hk
  change k ≤
    (if (1 : Site408) = i ∧ (2 : Site408) = j then 1 else 0) at hu
  by_cases h : (1 : Site408) = i ∧ (2 : Site408) = j
  · have hb : k ≤ 1 := by
      simpa only [if_pos h] using hu
    have he : k = 1 := Nat.le_antisymm hb hk
    obtain ⟨hi, hj⟩ := h
    subst i
    subst j
    subst k
    rfl
  · have hb : k ≤ 0 := by
      simpa only [if_neg h] using hu
    exact ((by decide : ¬ (1 : ℕ) ≤ 0) (Nat.le_trans hk hb)).elim

theorem legsExhaust408 (h : Leg408 plan408) :
    h = cargo408 ∨ h = ferry408 := by
  cases h with
  | inl t =>
      left
      exact congrArg
        (fun k : WholeReference.Task par408 =>
          (Sum.inl k : Leg408 plan408))
        (Subsingleton.elim t 0)
  | inr e =>
      right
      exact congrArg
        (fun k : Copy408 plan408 =>
          (Sum.inr k : Leg408 plan408))
        (copyUnique408 e)

theorem legsDistinct408 : cargo408 ≠ ferry408 := by
  unfold cargo408 ferry408
  intro h
  cases h

-- def_attr 的载货距离仍按原文使用 d_t，未替换为 d_h。

def origin408 {q : Plan par408} : Leg408 q → Site408
  | .inl h => data408.origin h
  | .inr e => e.val.1

def destination408 {q : Plan par408} : Leg408 q → Site408
  | .inl h => data408.destination h
  | .inr e => e.val.2.1

def release408 {q : Plan par408} : Leg408 q → ℝ
  | .inl h => data408.release h
  | .inr _ => 0

def handling408 {q : Plan par408} : Leg408 q → ℝ
  | .inl _ => data408.loadTime
  | .inr _ => 0

def distance408 {q : Plan par408} (t : WholeReference.Task par408) :
    Leg408 q → ℝ
  | .inl h => data408.distance (data408.origin h) (data408.destination t)
  | .inr e => data408.distance e.val.1 e.val.2.1

def departure408 {q : Plan par408} (a : Leg408 q → ℝ)
    (h : Leg408 q) : ℝ :=
  a h + handling408 h

def arrival408 {q : Plan par408} (t : WholeReference.Task par408)
    (a : Leg408 q → ℝ) (h : Leg408 q) : ℝ :=
  departure408 a h + 1000 * distance408 t h / data408.speed

def completion408 {q : Plan par408} (t : WholeReference.Task par408)
    (a : Leg408 q → ℝ) (h : Leg408 q) : ℝ :=
  arrival408 t a h + handling408 h

theorem handlingZero408 {q : Plan par408} (h : Leg408 q) :
    handling408 h = 0 := by
  cases h <;> rfl

theorem releaseZero408 {q : Plan par408} (h : Leg408 q) :
    release408 h = 0 := by
  cases h <;> rfl

theorem distanceZero408 {q : Plan par408}
    (t : WholeReference.Task par408) (h : Leg408 q) :
    distance408 t h = 0 := by
  cases h <;> rfl

theorem departureEq408 {q : Plan par408}
    (a : Leg408 q → ℝ) (h : Leg408 q) :
    departure408 a h = a h := by
  simp [departure408, handlingZero408]

theorem arrivalEq408 {q : Plan par408}
    (t : WholeReference.Task par408)
    (a : Leg408 q → ℝ) (h : Leg408 q) :
    arrival408 t a h = a h := by
  simp [arrival408, departureEq408, distanceZero408]

theorem completionEq408 {q : Plan par408}
    (t : WholeReference.Task par408)
    (a : Leg408 q → ℝ) (h : Leg408 q) :
    completion408 t a h = a h := by
  simp [completion408, arrivalEq408, handlingZero408]

-- L 是包含每个飞行标识的有限集合。Finset 的元素不重复。
-- 指示函数的乘积等价于两个条件合取的指示函数。

def stock408 {q : Plan par408} (t : WholeReference.Task par408)
    (a : Leg408 q → ℝ) (L : Finset (Leg408 q))
    (v : Site408) (τ : ℝ) : ℤ :=
  (data408.initial v : ℤ) +
    L.sum (fun h =>
      if destination408 h = v ∧ arrival408 t a h ≤ τ
      then (1 : ℤ) else 0) -
    L.sum (fun h =>
      if origin408 h = v ∧ departure408 a h ≤ τ
      then (1 : ℤ) else 0)

-- 前驱必须是同一架无人机的另一次飞行，且其完成不晚于本次准备开始。

def predecessor408 {q : Plan par408}
    (t : WholeReference.Task par408)
    (κ : Leg408 q → Vehicle408) (a : Leg408 q → ℝ)
    (h g : Leg408 q) : Prop :=
  g ≠ h ∧ κ g = κ h ∧ completion408 t a g ≤ a h

-- 最大准备时刻的判定保留原式中的非严格比较，无任何额外的破同序规则。

def locationClause408 {q : Plan par408}
    (t : WholeReference.Task par408)
    (κ : Leg408 q → Vehicle408) (a : Leg408 q → ℝ) : Prop :=
  ∀ h g, predecessor408 t κ a h g →
    (∀ r, predecessor408 t κ a h r → a r ≤ a g) →
    destination408 g = origin408 h

-- 对任意公开计划抽取必要片段，允许任意隐藏分配及准备时刻。
-- 对全部飞行求和通过完整枚举 L 表述，不依赖额外的排序选择。

def fragment408 (q : Plan par408) : Prop :=
  ∃ (t : WholeReference.Task par408)
    (κ : Leg408 q → Vehicle408) (a : Leg408 q → ℝ),
    (∀ h, release408 h ≤ a h) ∧
    (∀ L : Finset (Leg408 q), (∀ h, h ∈ L) →
      ∀ (v : Site408) (τ : ℝ), 0 ≤ τ →
        stock408 t a L v τ ≤ (data408.capacity v : ℤ)) ∧
    locationClause408 t κ a

theorem enumeration408 :
    ∀ h : Leg408 plan408,
      h ∈ ({cargo408, ferry408} : Finset (Leg408 plan408)) := by
  intro h
  rcases legsExhaust408 h with he | he <;> simp [he]

-- 若空载准备更晚，在载货到达时站1已有一架停放，违反其零容量。

theorem forcedTime408
    (t : WholeReference.Task par408)
    (a : Leg408 plan408 → ℝ)
    (hr : ∀ h, release408 h ≤ a h)
    (hp : ∀ L : Finset (Leg408 plan408), (∀ h, h ∈ L) →
      ∀ (v : Site408) (τ : ℝ), 0 ≤ τ →
        stock408 t a L v τ ≤ (data408.capacity v : ℤ)) :
    a ferry408 ≤ a cargo408 := by
  by_contra hlate
  have htime : 0 ≤ a cargo408 := by
    simpa only [releaseZero408] using hr cargo408
  have hb := hp {cargo408, ferry408} enumeration408 1 (a cargo408) htime
  have hn : cargo408 ∉ ({ferry408} : Finset (Leg408 plan408)) := by
    simp [legsDistinct408]
  have hi : data408.initial 1 = 0 := by decide
  have hc : data408.capacity 1 = 0 := by decide
  have hd1 : destination408 cargo408 = 1 := rfl
  have hd2 : destination408 ferry408 ≠ 1 := by decide
  have ho1 : origin408 cargo408 ≠ 1 := by decide
  have ho2 : origin408 ferry408 = 1 := rfl
  simp only [stock408, Finset.sum_insert hn, Finset.sum_singleton,
    arrivalEq408, departureEq408, hi, hc] at hb
  norm_num [hd1, hd2, ho1, ho2, hlate] at hb

-- 两次飞行必须分给唯一的无人机。
-- 空载是载货的前驱，并且是排除载货自身后唯一可能的前驱。

theorem impossible408 : ¬ fragment408 plan408 := by
  rintro ⟨t, κ, a, hr, hp, hl⟩
  have ht := forcedTime408 t a hr hp
  have hs : κ ferry408 = κ cargo408 :=
    (vehicleUnique408 (κ ferry408)).trans
      (vehicleUnique408 (κ cargo408)).symm
  have hpred : predecessor408 t κ a cargo408 ferry408 := by
    refine ⟨Ne.symm legsDistinct408, hs, ?_⟩
    rw [completionEq408]
    exact ht
  have hmax :
      ∀ r, predecessor408 t κ a cargo408 r → a r ≤ a ferry408 := by
    intro r hpr
    rcases legsExhaust408 r with he | he
    · exact (hpr.1 he).elim
    · exact le_of_eq (congrArg a he)
  have he := hl cargo408 ferry408 hpred hmax
  have hne : destination408 ferry408 ≠ origin408 cargo408 := by
    change (2 : Site408) ≠ 0
    decide
  exact hne he

-- 对模型的唯一要求是每个可行原始决策均能给出上述必要片段。
-- 该要求适用于本输入上的所有公开计划，没有预设待排除计划的不可达性。

theorem verified :
    (par408.sites = 6 ∧
      ∀ h : WholeReference.Task par408,
        data408.origin h ≠ data408.destination h ∧
        0 ≤ data408.release h) ∧
    (model par408).accepts data408 ∧
    feasible data408 raw408 ∧
    (model par408).value data408 raw408 = 0 ∧
    PlanGraph.Reachable (model par408) data408 plan408 0 ∧
    (¬ fragment408 plan408) ∧
    ∀ m : ModelJudge.Model (Input par408) (Plan par408) (Value par408),
      (∀ r : m.Raw data408, m.feasible data408 r →
        fragment408 (m.observe data408 r)) →
      (∀ z : Value par408, ¬ PlanGraph.Reachable m data408 plan408 z) ∧
      ¬ PlanGraph.Equivalent (model par408) m := by
  refine ⟨publicTask408, accepted408, feasible408, value408,
    reachable408, impossible408, ?_⟩
  intro m hm
  have hnone : ∀ z : Value par408,
      ¬ PlanGraph.Reachable m data408 plan408 z := by
    intro z
    rintro ⟨r, hr, hplan, _⟩
    have hf := hm r hr
    rw [hplan] at hf
    exact impossible408 hf
  refine ⟨hnone, ?_⟩
  intro heq
  exact hnone 0 ((heq.2 data408 accepted408 plan408 0).mp reachable408)

end
#check _root_.verified
#print axioms verified
