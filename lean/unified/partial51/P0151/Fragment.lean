import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: depot_input, candidate_binary, z_binary, z_one, size_def, sameDepot_def,
-- depOrder_binary, depOrder_zero, returnOK_binary, returnOK_zero, candidate_valid,
-- vOut_def, vRet_def, inventory
-- CLAIM: 单车、单库、单区段、单站、唯一编组大小为1、初始库存为0。
-- 区段于时刻1开始，耗时1，时域终点2，折返时间0。参考模型允许该车
-- 在就绪时间差为0时计入自身返回，故该方案可行且目标值为0。
-- 冻结原稿的库存片段则要求初始库存至少为1。任何满足该片段的模型
-- 在此输入上均无可行提升，因而与实际参考模型的联合图不等价。
-- LINK: 该输入属于公开输入域，所有时间及库存数据非负，周期从0开始，
-- 长度为2，无起终点需求。唯一车库的归属记录为1，首末区段均为唯一区段。
-- 将原稿有关求和按单元素集合准确展开，保留选择、顺序、返回及联合计数
-- 的隐藏变量。candidate_valid 禁止自身候选，returnOK_zero 随之强制归零。
-- 证明甚至允许任意选择候选输入记录，因此不依赖额外候选表的编码方式。
-- 其余约束无需假定可行，增加约束不能消除已证明的库存矛盾。

open WholeReference
open scoped BigOperators

abbrev p151Param : Parameter where
  trains := 1
  extraSegments := fun _ => 0
  stops := fun _ => 1
  stations := 1
  depots := 1
  sizes := 1
  periods := 1
  resourceIds := 1
  serviceRecords := 0

noncomputable def p151Input : Input p151Param where
  size := fun _ => 1
  duration := fun _ _ _ => 1
  resource := fun _ _ => {0}
  startDepot := fun _ => 0
  endDepot := fun _ => 0
  inventory := fun _ => 0
  stockPerCar := 1
  horizon := 2
  bigM := 4
  headway := 1
  couple := 1
  decouple := 1
  turnaround := 0
  dwell := 0
  periodStart := 0
  periodLength := 2
  station := fun _ _ => 0
  stationSegment := fun _ _ => 0
  serves := fun h => Fin.elim0 h
  boardAt := fun h => Fin.elim0 h
  leaveAt := fun h => Fin.elim0 h
  serviceOrder := fun _ => 0
  rate := fun _ _ _ => 0

noncomputable def p151Plan : Plan p151Param where
  consist := fun _ => 0
  start := fun _ _ => 1
  boarded := fun _ => 0

theorem p151Unique (i j : Fin 1) : i = j :=
  Subsingleton.elim i j

theorem p151TrainSum (f : Train p151Param → ℝ) :
    (∑ k, f k) = f 0 := by
  have hu : (Finset.univ : Finset (Train p151Param)) = {0} := by
    apply Finset.ext
    intro i
    rw [Finset.mem_singleton]
    exact ⟨fun _ => p151Unique i 0, fun _ => Finset.mem_univ i⟩
  rw [hu, Finset.sum_singleton]

theorem p151RecordSum (f : Record p151Param → ℝ) :
    (∑ h, f h) = 0 := by
  have hu : (Finset.univ : Finset (Record p151Param)) = ∅ := by
    apply Finset.ext
    intro h
    exact Fin.elim0 h
  rw [hu, Finset.sum_empty]

theorem p151Legal : (model p151Param).accepts p151Input := by
  change legal p151Input
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [p151Input]
  · norm_num [p151Input]
  · intro n
    exact Nat.zero_lt_succ 0
  · intro h
    exact Fin.elim0 h
  · intro a
    exact Fin.elim0 a

theorem p151Times : timesOk p151Input p151Plan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k e
    norm_num [p151Input, p151Plan]
  · intro k e f hef
    have heq : e = f := p151Unique e f
    subst f
    exact (Nat.succ_ne_self e.val hef).elim
  · intro i j e f hij
    exact (ne_of_lt hij (p151Unique i j)).elim
  · intro k u
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, 1, ?_⟩
    norm_num [stationTime, periodBegin, p151Input, p151Plan]

-- 最后记录时刻和出发时刻都是1，编组大小为1，折返时间为0。
theorem p151Gap (i j : Train p151Param) :
    readyGap p151Input p151Plan i j = 0 := by
  norm_num [readyGap, trainSize, depart, p151Input, p151Plan]

theorem p151Depot : depotOk p151Input p151Plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact (hij (p151Unique i j)).elim
  · intro i j _
    rw [p151Gap]
    norm_num [p151Input]
  · intro i
    rw [p151TrainSum, p151TrainSum]
    rw [p151Gap]
    norm_num [trainSize, depart, p151Input, p151Plan]

theorem p151Feasible : feasible p151Input p151Plan := by
  refine ⟨p151Times, p151Depot, ?_, ?_, ?_⟩
  · intro a
    exact Fin.elim0 a
  · intro h
    exact Fin.elim0 h
  · intro k u
    norm_num [p151RecordSum, trainSize, p151Input, p151Plan]

theorem p151Value :
    (model p151Param).value p151Input p151Plan = 0 := by
  exact p151RecordSum
    (fun h => waiting p151Input p151Plan h - p151Plan.boarded h)

theorem p151Reachable :
    PlanGraph.Reachable (model p151Param) p151Input p151Plan 0 := by
  exact ⟨p151Plan, p151Feasible, rfl, p151Value⟩

-- 原稿的零一记录使用实数表示。
def p151Bit (a : ℝ) : Prop :=
  a = 0 ∨ a = 1

-- vOut_def 与 vRet_def 的完整单项约束，联合计数本身取自然数。
def p151Joint (v : ℕ) (a b : ℝ) : Prop :=
  0 ≤ (v : ℝ) ∧
  (v : ℝ) ≤ a ∧
  (v : ℝ) ≤ b ∧
  a + b - 1 ≤ (v : ℝ)

-- n 为唯一候选大小，F 为初始库存，c 为唯一的候选返回输入记录。
-- 唯一车库的归属为1，因此 sameDepot_def 的存在条件成立。
-- 两个列车下标均为0，反向出库记录与正向出库记录是同一变量。
-- 所有单元素求和保留其唯一被加项，库存减法在实数中进行。
def p151FrozenInventory (n F : ℕ) (c : ℝ) : Prop :=
  ∃ (z δ w y : ℝ) (s vo vr : ℕ),
    p151Bit c ∧
    p151Bit z ∧
    z = 1 ∧
    (s : ℝ) = (n : ℝ) * z ∧
    p151Bit δ ∧
    δ = 1 ∧
    p151Bit w ∧
    ((δ ≠ 1 ∨ (0 : Fin 1) = 0) → w = 0) ∧
    p151Bit y ∧
    (c ≠ 1 → y = 0) ∧
    (c = 1 → δ = 1 ∧ (0 : Fin 1) ≠ 0) ∧
    p151Joint vo w z ∧
    p151Joint vr y z ∧
    (s : ℝ) ≤ ((F : ℝ) + (n : ℝ) * (vr : ℝ)) -
      (n : ℝ) * (vo : ℝ)

-- 对该原稿片段消去全部隐藏变量，得到精确的充要条件。
theorem p151Projection (n F : ℕ) (c : ℝ) :
    p151FrozenInventory n F c ↔
      c = 0 ∧ (n : ℝ) ≤ (F : ℝ) := by
  constructor
  · rintro ⟨z, δ, w, y, s, vo, vr, hc, _, hz, hs, _, _, _,
      hw, _, hy, hvalid, hout, hret, hinv⟩
    have hcn : c ≠ 1 := by
      intro h
      exact (hvalid h).2 rfl
    have hc0 : c = 0 := hc.resolve_right hcn
    have hw0 : w = 0 := hw (Or.inr rfl)
    have hy0 : y = 0 := hy hcn
    have hvo : (vo : ℝ) = 0 := by
      apply le_antisymm
      · exact le_trans hout.2.1 (le_of_eq hw0)
      · exact hout.1
    have hvr : (vr : ℝ) = 0 := by
      apply le_antisymm
      · exact le_trans hret.2.1 (le_of_eq hy0)
      · exact hret.1
    rw [hz, mul_one] at hs
    refine ⟨hc0, ?_⟩
    simpa only [hs, hvo, hvr, mul_zero, add_zero, sub_zero] using hinv
  · rintro ⟨hc, hstock⟩
    subst c
    refine ⟨1, 1, 0, 0, n, 0, 0, ?_⟩
    norm_num [p151Bit, p151Joint] at hstock ⊢
    exact hstock

-- 即使不预先固定候选表，也不存在满足原稿片段的库存提升。
theorem p151NoInventoryLift :
    ¬ ∃ (F : ℕ) (c : ℝ),
      (F : ℝ) = p151Input.inventory 0 ∧
      p151FrozenInventory (p151Input.size 0) F c := by
  rintro ⟨F, c, hF, hfrag⟩
  have hbound := ((p151Projection (p151Input.size 0) F c).mp hfrag).2
  rw [hF] at hbound
  norm_num [p151Input] at hbound

-- 对任意原稿实现，只要求其每个可行原始决策具有上述必要片段的提升。
-- 不限制其原始决策类型、观测函数、其余约束或目标值的实现方式。
theorem verified :
    (model p151Param).accepts p151Input ∧
    (model p151Param).feasible p151Input p151Plan ∧
    (model p151Param).value p151Input p151Plan = 0 ∧
    PlanGraph.Reachable (model p151Param) p151Input p151Plan 0 ∧
    ∀ m : ModelJudge.Model (Input p151Param) (Plan p151Param) (Value p151Param),
      (∀ x : m.Raw p151Input, m.feasible p151Input x →
        ∃ (F : ℕ) (c : ℝ),
          (F : ℝ) = p151Input.inventory 0 ∧
          p151FrozenInventory (p151Input.size 0) F c) →
      (¬ ∃ x : m.Raw p151Input, m.feasible p151Input x) ∧
      (¬ PlanGraph.Reachable m p151Input p151Plan 0) ∧
      ¬ PlanGraph.Equivalent (model p151Param) m := by
  refine ⟨p151Legal, p151Feasible, p151Value, p151Reachable, ?_⟩
  intro m hfaithful
  have hempty : ¬ ∃ x : m.Raw p151Input, m.feasible p151Input x := by
    rintro ⟨x, hx⟩
    exact p151NoInventoryLift (hfaithful x hx)
  have hmissing : ¬ PlanGraph.Reachable m p151Input p151Plan 0 := by
    rintro ⟨x, hx, _, _⟩
    exact hempty ⟨x, hx⟩
  refine ⟨hempty, hmissing, ?_⟩
  intro heq
  exact hmissing ((heq.2 p151Input p151Legal p151Plan 0).mp p151Reachable)
#check _root_.verified
#print axioms verified
