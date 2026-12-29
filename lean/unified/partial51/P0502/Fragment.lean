import WholeReference
import PlanGraph
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: necessary
-- IDS: sets, data_domains, disturbance_law, planned_motion, state_and_physical_domain,
-- active_headway_speed, active_pre_swap_recursion, execution_handover, spare_bookkeeping,
-- availability, feasible_assignments, admissible_policies, infinite_horizon_objective
-- CLAIM: 取 N=M=Δ=E=1，L=2，其余非负参数及初始状态均取零。
-- 参考模型接受该输入，允许在时刻零不派车、时刻一派车，且总成本为 some 0。
-- 两次决策的状态完全相同。原稿的单一状态反馈函数必须在这两次决策给出相同指派。
-- 因此任何满足下述原稿必要片段的模型均与实际 WholeReference.model 不等价。
-- LINK: 见证属于原稿公开输入域，扰动为单点零分布，车距为零，计划与在班速度均为一。
-- 空驶距离采用真实环线短弧，退班时原车空载，所有计费率为零，清点约定取 η=0。
-- 片段存在量化私有状态轨迹、反馈函数、指派及交换前位置和人数，只要求实际路径上的公开指派一致。
-- 使用首次正执行时刻的交接与备用车记账方程，不依赖负时刻历史、连续插值唯一性或 Bellman 方程。
-- 反例针对原稿 π:Ω→actions 的时间无关性，不要求双方私有提升相同。

open WholeReference MeasureTheory Filter Classical
open scoped BigOperators Topology

noncomputable section

abbrev bus502Param : WholeReference.Parameter :=
  ⟨1, 1, Unit⟩

def bus502Initial : State bus502Param where
  delay := fun _ => 0
  passengers := fun _ => 0
  left := fun _ => 0
  location := fun _ => 0

def bus502Coord (x : ℝ) : ℝ :=
  x - 2 * (⌊x / 2⌋ : ℝ)

def bus502Distance (x y : ℝ) : ℝ :=
  min |bus502Coord x - bus502Coord y|
    (2 - |bus502Coord x - bus502Coord y|)

theorem bus502DistanceBound (x y : ℝ) :
    bus502Distance x y ≤ 1 := by
  have h : ∀ r : ℝ, min r (2 - r) ≤ 1 := by
    intro r
    rcases le_total r 1 with hr | hr
    · exact le_trans (min_le_left _ _) hr
    · exact le_trans (min_le_right _ _) (by linarith)
  exact h |bus502Coord x - bus502Coord y|

-- 单班次的循环前车就是自身，故车距为零。
-- H=S/2=1，V=v=1，Φ(v/H)=1，交换前载客量恒为零。
def bus502Data : Input bus502Param where
  ms := inferInstanceAs (MeasurableSpace Unit)
  law := Measure.dirac ()
  initial := bus502Initial
  delta := 1
  length := 2
  speed := 1
  alight := 0
  rate := 0
  scheduled := fun t _ => (t : ℝ)
  reached := fun t s _ i => (t : ℝ) - s.delay i + 1 + 0
  occupancy := fun _ s _ i =>
    max (s.passengers i * (1 - ((1 : ℝ) / 1) * (2 - 1 / 1))) 0 + 0 * 0
  countAfter := fun _ _ _ _ => 0
  deadhead := bus502Distance
  activeIntegral := fun _ _ _ _ _ => 0
  retiredIntegral := fun _ _ _ _ _ => 0

def bus502Available (r : ℝ) : ℝ :=
  if r = 0 then 1 else 0

def bus502Replacement (t : ℕ) (r : ℝ) : ℝ :=
  if t = 1 then bus502Available r else 0

def bus502Policy : Plan bus502Param := fun t s =>
  { replacement := fun m _ => bus502Replacement t (s.left m)
    available := fun m => bus502Available (s.left m) }

theorem bus502Accepted :
    (WholeReference.model bus502Param).accepts bus502Data := by
  change IsProbabilityMeasure (Measure.dirac ()) ∧
    0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧
    0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧
    0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ)
  exact ⟨inferInstance, Nat.zero_lt_succ 0, Nat.zero_lt_succ 0,
    by norm_num, zero_lt_one, le_rfl, le_rfl⟩

theorem bus502Single (f : Fin 1 → ℝ) :
    (∑ i, f i) = f 0 := by
  simp [Fin.sum_univ_succ]

theorem bus502Binary (t : ℕ) (r : ℝ) :
    bus502Replacement t r = 0 ∨ bus502Replacement t r = 1 := by
  by_cases ht : t = 1
  · by_cases hr : r = 0 <;>
      simp [bus502Replacement, bus502Available, ht, hr]
  · simp [bus502Replacement, ht]

theorem bus502Bounds (t : ℕ) (r : ℝ) :
    0 ≤ bus502Replacement t r ∧ bus502Replacement t r ≤ 1 := by
  rcases bus502Binary t r with h | h <;> norm_num [h]

theorem bus502Row (t : ℕ) (s : State bus502Param)
    (m : Fin bus502Param.nSpare) :
    (∑ i, (bus502Policy t s).replacement m i) =
      bus502Replacement t (s.left m) := by
  exact bus502Single (fun _ => bus502Replacement t (s.left m))

theorem bus502Eligible (t : ℕ) (s : State bus502Param)
    (hs : ∀ m, 0 ≤ s.left m) :
    eligible bus502Data t s (bus502Policy t s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    rw [bus502Row]
    by_cases h : s.left m = 0
    · by_cases ht : t = 1 <;>
        norm_num [bus502Policy, bus502Data, bus502Available,
          bus502Replacement, h, ht]
    · have hp : 0 < s.left m := lt_of_le_of_ne (hs m) (Ne.symm h)
      have ha : s.left m ≤ s.left m + 1 := by linarith
      simp [bus502Policy, bus502Data, bus502Available,
        bus502Replacement, h, hp, ha]
  · intro i
    change (∑ m : Fin 1, bus502Replacement t (s.left m)) ≤ (1 : ℝ)
    rw [bus502Single]
    exact (bus502Bounds t (s.left 0)).2
  · intro m i
    refine ⟨bus502Binary t (s.left m), ?_⟩
    intro _
    change bus502Distance (s.location m)
      (bus502Data.scheduled (t + bus502Data.delta) i) / 1 ≤
        ((1 : ℕ) : ℝ)
    rw [div_one, Nat.cast_one]
    exact bus502DistanceBound _ _

theorem bus502AdvanceNonnegative (t : ℕ) (s : State bus502Param)
    (ω : bus502Param.Shock) (m : Fin bus502Param.nSpare) :
    0 ≤ (advance bus502Data t s ω (bus502Policy t s)).left m := by
  change 0 ≤
    (∑ i, (bus502Policy t s).replacement m i *
      duration bus502Data t s ω i) +
    (1 - ∑ i, (bus502Policy t s).replacement m i) *
      max (s.left m - (bus502Data.delta : ℝ)) 0
  rw [bus502Row]
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg
    · exact (bus502Bounds t (s.left m)).1
    · norm_num [duration, bus502Data]
  · exact mul_nonneg (sub_nonneg.mpr (bus502Bounds t (s.left m)).2)
      (le_max_right _ _)

theorem bus502Feasible :
    (WholeReference.model bus502Param).feasible bus502Data bus502Policy := by
  change admissible bus502Data bus502Policy
  unfold admissible
  refine Filter.eventually_of_forall ?_
  intro ω n
  refine bus502Eligible (n * bus502Data.delta)
    (WholeReference.trace bus502Data bus502Policy ω n) ?_
  intro m
  cases n with
  | zero =>
    simp [WholeReference.trace, bus502Data, bus502Initial]
  | succ n =>
    rw [WholeReference.trace]
    exact bus502AdvanceNonnegative (n * bus502Data.delta)
      (WholeReference.trace bus502Data bus502Policy ω n) ω m

-- 直接核实参考轨迹在第一次执行之后回到同一个公开状态。
theorem bus502ReferenceReturn :
    WholeReference.trace bus502Data bus502Policy () 1 = bus502Initial := by
  rw [WholeReference.trace, WholeReference.trace]
  norm_num [advance, bus502Data, bus502Initial, bus502Policy,
    bus502Replacement, bus502Available, max_def]

theorem bus502PathZero (t : ℕ) :
    pathCost bus502Data bus502Policy t =
      fun _ : Unit => (0 : ℝ) := by
  funext ω
  simp [pathCost, bus502Data]

theorem bus502CostZero (t : ℕ) :
    cost bus502Data bus502Policy t = some 0 := by
  have hi : Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ()) :=
    integrable_const _
  unfold cost
  rw [bus502PathZero t]
  change (if Integrable (fun _ : Unit => (0 : ℝ)) (Measure.dirac ()) then
    some (∫ _ω : Unit, (0 : ℝ) ∂(Measure.dirac ())) else none) = some 0
  rw [if_pos hi]
  simp

theorem bus502LimitChoice (f : ℕ → EReal)
    (hf : Tendsto f atTop (𝓝 (0 : EReal))) :
    (if h : ∃ u, Tendsto f atTop (𝓝 u) then
      some (Classical.choose h) else none) = some 0 := by
  have he : ∃ u, Tendsto f atTop (𝓝 u) := ⟨0, hf⟩
  rw [dif_pos he]
  exact congrArg some (tendsto_nhds_unique (Classical.choose_spec he) hf)

theorem bus502ValueZero :
    (WholeReference.model bus502Param).value bus502Data bus502Policy =
      some (0 : EReal) := by
  change total (cost bus502Data bus502Policy) = some (0 : EReal)
  have hc : cost bus502Data bus502Policy = fun _ => some (0 : ℝ) :=
    funext bus502CostZero
  rw [hc]
  unfold total
  have hall : ∀ _n : ℕ, (some (0 : ℝ)).isSome = true := fun _ => rfl
  rw [if_pos hall]
  apply bus502LimitChoice
  change Tendsto
    (fun b : ℕ => ((∑ _n in Finset.range b, (0 : ℝ) : ℝ) : EReal))
    atTop (𝓝 (0 : EReal))
  simp only [Finset.sum_const_zero, EReal.coe_zero]
  exact tendsto_const_nhds

theorem bus502ReferencePoint :
    PlanGraph.Reachable (WholeReference.model bus502Param)
      bus502Data bus502Policy (some (0 : EReal)) := by
  exact ⟨bus502Policy, bus502Feasible, rfl, bus502ValueZero⟩

-- 原稿必要片段。唯一班次、唯一备用车使两种指派和均等于 z t。
-- 变量 g 是原稿反馈策略的唯一配对分量，s 与 z 是私有实际轨迹。
-- y、o 是第一次执行前的累计位置和人数。
-- 时间零不需要任何虚构的负时刻指派。
def bus502Fragment (p : Plan bus502Param) : Prop :=
  ∃ (g : State bus502Param → ℝ)
    (s : ℕ → State bus502Param) (z : ℕ → ℝ) (y o : ℝ),
    s 0 = bus502Initial ∧
    (∀ t, z t = (p t (s t)).replacement 0 0) ∧
    (∀ t, z t = g (s t)) ∧
    (∀ t, z t = 0 ∨ z t = 1) ∧
    y = bus502Data.reached 0 (s 0) () 0 ∧
    o = bus502Data.occupancy 0 (s 0) () 0 ∧
    s 1 =
      { delay := fun _ =>
          (1 : ℝ) - (z 0 * 1 + (1 - z 0) * y)
        passengers := fun _ =>
          (1 - z 0) * o + z 0 * 0 * 0 * 0
        left := fun _ =>
          if z 0 > 0 then z 0 * (1 / 1 + 0 * o)
          else max ((s 0).left 0 - 1) 0
        location := fun _ => z 0 * y }

-- 从交接与记账方程推导状态重现，再使用同一反馈函数推导指派限制。
theorem bus502ForcedRepeat (p : Plan bus502Param)
    (hf : bus502Fragment p)
    (hidle : (p 0 bus502Initial).replacement 0 0 = 0) :
    (p 1 bus502Initial).replacement 0 0 = 0 := by
  obtain ⟨g, s, z, y, o, hs, hp, hg, _, hy, ho, hstep⟩ := hf
  have hz : z 0 = 0 := by
    rw [hp 0, hs, hidle]
  have hreturn : s 1 = bus502Initial := by
    rw [hstep, hz, hy, ho, hs]
    norm_num [bus502Data, bus502Initial, max_def]
  calc
    (p 1 bus502Initial).replacement 0 0 = z 1 := by
      rw [hp 1, hreturn]
    _ = g (s 1) := hg 1
    _ = g (s 0) := by rw [hreturn, hs]
    _ = z 0 := (hg 0).symm
    _ = 0 := hz

theorem bus502NoFragment :
    ¬ bus502Fragment bus502Policy := by
  intro hf
  have hidle : (bus502Policy 0 bus502Initial).replacement 0 0 = 0 := by
    norm_num [bus502Policy, bus502Replacement]
  have h := bus502ForcedRepeat bus502Policy hf hidle
  norm_num [bus502Policy, bus502Replacement, bus502Available,
    bus502Initial] at h

-- 对任意私有提升类型和任意目标实现，只要每个可行提升保留该必要片段，
-- 就连参考见证的公开计划本身也无法提升，因而联合计划成本图必然不同。
theorem verified :
    (WholeReference.model bus502Param).accepts bus502Data ∧
    WholeReference.trace bus502Data bus502Policy () 1 = bus502Initial ∧
    PlanGraph.Reachable (WholeReference.model bus502Param)
      bus502Data bus502Policy (some (0 : EReal)) ∧
    ∀ candidate : ModelJudge.Model (Input bus502Param)
        (Plan bus502Param) (WholeReference.Value bus502Param),
      (∀ x : candidate.Raw bus502Data,
        candidate.feasible bus502Data x →
          bus502Fragment (candidate.observe bus502Data x)) →
      ¬ PlanGraph.Equivalent (WholeReference.model bus502Param) candidate := by
  refine ⟨bus502Accepted, bus502ReferenceReturn, bus502ReferencePoint, ?_⟩
  intro candidate hfaithful hequiv
  obtain ⟨x, hx, hp, _⟩ :=
    (hequiv.2 bus502Data bus502Accepted bus502Policy
      (some (0 : EReal))).mp bus502ReferencePoint
  have hfragment := hfaithful x hx
  rw [hp] at hfragment
  exact bus502NoFragment hfragment

end
#check _root_.verified
#print axioms verified
