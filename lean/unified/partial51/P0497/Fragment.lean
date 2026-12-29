import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: contradiction
-- IDS: inp_data, inp_law, def_v, c27, c28, c46, def_p0, def_sg0, def_p, obj
-- CLAIM: 单车单期，容器容量与初始空间均为 1，唯一日程为空，确定需求为 1。
-- 参考模型接受该输入，空路线可行，准确目标值为 2。原稿的初始存活概率方程
-- 却要求同一个数同时等于 0 和 1。任何保留该方程及公开访问量含义的模型均不等价。
-- LINK: 直接保留 def_sg0 在 v=0 时的两条赋值，σ 的实数自变量是根空间 A，
-- 时期与根时期固定为 1 和 0。相同空间对应同一个函数值，不能拆成两个独立变量。
-- 另由 c27、c28、c46 的隐藏日程选择证明原稿片段自身无解，不依赖公开方案的选取。
-- 这是题面一般输入域内的实例，非指定的每天必访算例。误差联合分布及边缘均为零点质量。
-- 车场为 2、3，容器为 0，处置点为 1，期外起点取 3，外生工作量界可取 0 和 1。
-- 证明无需改写其他概率递推、行程提取或工作量条款，也不依赖这些条款的歧义。

open WholeReference MeasureTheory
open scoped BigOperators

noncomputable section

abbrev p497Par : Parameter := ⟨1, 4, 0⟩

def p497Data : Input p497Par where
  bins := {0}
  dumps := {1}
  depots := {2, 3}
  start := fun _ t => if t.val = 0 then {2} else {3}
  finish := fun _ _ => {3}
  accessible := fun _ _ _ => true
  levels := fun _ => {1}
  calendar := fun _ => {∅}
  size := fun _ => 1
  observed := fun _ => 1
  mean := fun _ _ => 1
  distance := fun i j => if i = j then 0 else 1
  time := fun _ _ _ => 1
  service := fun _ => 0
  early := fun _ => 0
  late := fun _ => 2
  capacity := fun _ => 1
  hours := fun _ _ => 3
  activate := fun _ => 1
  mileage := fun _ => 1
  wage := fun _ => 1
  overflowFee := fun _ => 1
  emergency := fun _ => 1
  detour := fun _ _ _ => 2
  fraction := 0
  joint := Measure.dirac (fun _ _ => (0 : ℝ))
  marginal := Measure.dirac (0 : ℝ)
  finiteMarginal := by infer_instance

def p497Idle : Plan p497Par where
  arc := fun _ _ _ _ => false
  visit := fun _ _ _ => false
  used := fun _ _ => false
  chosen := fun _ => ∅
  target := fun _ _ => none
  quantity := fun _ _ _ => 0
  load := fun _ _ _ => 0
  beginAt := fun _ _ _ => 0
  inventory := fun _ t => if t.val = 0 then 1 else 0
  lower := fun _ _ => 0
  upper := fun _ _ => 0
  minimum := 0
  maximum := 1

theorem p497OnlyDay (t : Day p497Par) : t = 0 := by
  apply Fin.ext
  have hlt : t.val < 1 := t.isLt
  exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.zero_le _)

theorem p497Accepts : (WholeReference.model p497Par).accepts p497Data := by
  change WholeReference.domain p497Data
  refine ⟨by decide, ⟨2, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi
    have hi0 : i = 0 := Finset.mem_singleton.mp hi
    subst i
    decide
  · apply Finset.disjoint_left.mpr
    intro i hi
    simp [p497Data] at hi
    rcases hi with rfl | rfl <;> decide
  · intro i _
    rfl
  · norm_num [p497Data]
  · exact le_rfl
  · exact zero_le_one
  · simp [p497Data]
  · simp [p497Data]
  · change Integrable (fun x : ℝ => x) (Measure.dirac (0 : ℝ))
    have hzero : Integrable (fun _ : ℝ => (0 : ℝ))
        (Measure.dirac (0 : ℝ)) := integrable_const (0 : ℝ)
    apply hzero.congr
    change ∀ᵐ x : ℝ ∂(Measure.dirac (0 : ℝ)), (0 : ℝ) = x
    rw [ae_iff, Measure.dirac_apply]
    simp [Set.indicator]
  · simp [p497Data, integral_dirac]
  · intro i _ t
    have hmeas : Measurable (fun ξ : Errors p497Par => ξ i t) :=
      (measurable_pi_apply t).comp (measurable_pi_apply i)
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hmeas hs]
    by_cases hz : (0 : ℝ) ∈ s <;>
      simp [p497Data, Measure.dirac_apply, Set.indicator, hz]
  · intro k t
    have ht : t = 0 := p497OnlyDay t
    subst t
    refine ⟨?_, ?_, ?_, ⟨3, ?_⟩, ?_⟩
    · change ({2} : Finset (Fin 4)) ⊆ {2, 3}
      simp
    · change ({3} : Finset (Fin 4)) ⊆ {2, 3}
      simp
    · change ({3} : Finset (Fin 4)) ⊆ {2, 3}
      simp
    · change (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) ∩ {3}
      simp
    · norm_num [p497Data]

theorem p497Feasible : WholeReference.feasible p497Data p497Idle := by
  refine ⟨le_rfl, zero_le_one, ?_, ?_⟩
  · intro i _
    unfold WholeReference.stock
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [p497Idle, p497Data]
    · rfl
    · intro t
      change (0 : ℝ) ≤ if t.val = 0 then 1 else 0
      split
      · exact zero_le_one
      · exact le_rfl
    · norm_num [p497Data, p497Idle, bit]
    · intro t
      have ht : t = 0 := p497OnlyDay t
      subst t
      norm_num [p497Data, p497Idle, bit, level, Option.getD]
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · simp [p497Idle]
    · simp [p497Idle]
    · intro t
      norm_num [WholeReference.route, outgoing, incoming, bit,
        WholeReference.hours, p497Idle, p497Data]

-- 唯一需求实现恰好达到根空间，按参考模型的非严格阈值发生满溢。
theorem p497Hit : WholeReference.hit p497Data 0 0 0 1 = 1 := by
  let e : Errors p497Par := fun _ _ => 0
  let E : Set (Errors p497Par) :=
    {ξ | (1 : ℝ) ≤ WholeReference.total p497Data 0 0 1 ξ}
  have he : e ∈ E := by
    change (1 : ℝ) ≤
      ∑ t : Fin 1, if 0 ≤ t.val ∧ t.val < 1 then (1 : ℝ) + 0 else 0
    rw [Fin.sum_univ_one]
    norm_num
  change ((Measure.dirac e) E).toReal = 1
  rw [Measure.dirac_apply, Set.indicator_of_mem he]
  simp

theorem p497OverflowZero :
    WholeReference.overflow p497Data p497Idle 0 0 = 0 := by
  norm_num [WholeReference.overflow, p497Data]

theorem p497OverflowOne :
    WholeReference.overflow p497Data p497Idle 0 1 = 1 := by
  have hc : (0 : Day p497Par) ∉ p497Idle.chosen 0 := by
    simp [p497Idle]
  have hn : ¬ p497Data.observed 0 ≤ 0 := by
    norm_num [p497Data]
  simpa [WholeReference.overflow, WholeReference.risk, hc, hn] using p497Hit

theorem p497Penalty : WholeReference.penalty p497Data p497Idle = 2 := by
  have hb : p497Data.bins = {0} := rfl
  have hrate (n : ℕ) :
      p497Data.overflowFee 0 +
        (if ∃ u ∈ p497Idle.chosen 0, u.val = n then 0
         else p497Data.emergency 0) = 2 := by
    norm_num [p497Data, p497Idle]
  unfold WholeReference.penalty
  rw [hb, Finset.sum_singleton]
  simp only [hrate]
  change (∑ t : Fin 2,
    (2 : ℝ) * WholeReference.overflow p497Data p497Idle 0 t.val) = 2
  rw [Fin.sum_univ_two]
  change (2 : ℝ) * WholeReference.overflow p497Data p497Idle 0 0 +
    2 * WholeReference.overflow p497Data p497Idle 0 1 = 2
  rw [p497OverflowZero, p497OverflowOne]
  norm_num

theorem p497Value :
    (WholeReference.model p497Par).value p497Data p497Idle = 2 := by
  have hp : WholeReference.planned p497Data p497Idle = 0 := by
    simp [WholeReference.planned, WholeReference.hours, p497Idle, bit]
  have hf : WholeReference.failure p497Data p497Idle = 0 := by
    simp [WholeReference.failure, WholeReference.segments, p497Idle]
  change WholeReference.planned p497Data p497Idle +
    WholeReference.penalty p497Data p497Idle +
    WholeReference.failure p497Data p497Idle = 2
  rw [hp, p497Penalty, hf]
  norm_num

-- 原稿 def_p0 和 def_sg0 未访问分支的原样截取。
-- σ A 表示 σ_i(1;0,A)。即使放宽概率的取值域至全体实数，矛盾仍然成立。
def p497InitialFragment {a : Parameter} (d : Input a) (i : Node a)
    (v : ℝ) : Prop :=
  ∃ (p₀ : ℝ) (σ : ℝ → ℝ),
    p₀ = (if d.observed i ≤ 0 then 1 else 0) ∧
    (v = 0 →
      σ (d.size i) = p₀ ∧
      σ (d.observed i) = 1 - p₀)

-- 原稿的隐藏二元日程选择及第零期的日程成员等式。
def p497CalendarFragment {a : Parameter} (d : Input a) (i : Node a)
    (v : ℝ) : Prop :=
  ∃ c : Finset (Day a) → ℝ,
    (∀ r ∈ d.calendar i, c r = 0 ∨ c r = 1) ∧
    (∑ r ∈ d.calendar i, c r) = 1 ∧
    v = ∑ r ∈ d.calendar i,
      (if (0 : Day a) ∈ r then (1 : ℝ) else 0) * c r

-- 同一根空间的两次赋值迫使正容量且初始空间等于容量的容器必须被访问。
theorem p497ForcedVisit {a : Parameter} {d : Input a} {i : Node a} {v : ℝ}
    (h : p497InitialFragment d i v)
    (he : d.observed i = d.size i) (hp : 0 < d.size i) :
    v ≠ 0 := by
  intro hv
  obtain ⟨p₀, σ, h₀, hs⟩ := h
  obtain ⟨ha, hb⟩ := hs hv
  rw [he, if_neg (not_le.mpr hp)] at h₀
  rw [he, ha, h₀] at hb
  norm_num at hb

-- 唯一合法日程为空，故任意隐藏日程选择都只能给出 v=0。
theorem p497CalendarZero {v : ℝ}
    (h : p497CalendarFragment p497Data 0 v) : v = 0 := by
  obtain ⟨c, _, _, hv⟩ := h
  simpa [p497Data] using hv

theorem p497InternalContradiction :
    ¬ ∃ v : ℝ, p497CalendarFragment p497Data 0 v ∧
      p497InitialFragment p497Data 0 v := by
  rintro ⟨v, hc, hs⟩
  exact p497ForcedVisit hs rfl zero_lt_one (p497CalendarZero hc)

-- 图层面的结论仅要求每个可行提升保留初始概率片段及 def_v。
-- 不限制候选模型的原始变量类型、其他隐藏变量、目标实现或接受谓词。
theorem verified :
    (WholeReference.model p497Par).accepts p497Data ∧
    (WholeReference.model p497Par).feasible p497Data p497Idle ∧
    (WholeReference.model p497Par).value p497Data p497Idle = 2 ∧
    PlanGraph.Reachable (WholeReference.model p497Par)
      p497Data p497Idle 2 ∧
    (¬ ∃ v : ℝ, p497CalendarFragment p497Data 0 v ∧
      p497InitialFragment p497Data 0 v) ∧
    ∀ m : ModelJudge.Model (Input p497Par) (Plan p497Par) ℝ,
      (∀ w : m.Raw p497Data, m.feasible p497Data w →
        p497InitialFragment p497Data 0
          (∑ k, WholeReference.bit ((m.observe p497Data w).visit k 0 0))) →
      ¬ PlanGraph.Equivalent (WholeReference.model p497Par) m := by
  have hr : PlanGraph.Reachable (WholeReference.model p497Par)
      p497Data p497Idle 2 :=
    ⟨p497Idle, p497Feasible, rfl, p497Value⟩
  refine ⟨p497Accepts, p497Feasible, p497Value, hr,
    p497InternalContradiction, ?_⟩
  intro m hm heq
  obtain ⟨w, hw, hobs, _⟩ :=
    (heq.2 p497Data p497Accepts p497Idle 2).mp hr
  have hs := hm w hw
  rw [hobs] at hs
  apply p497ForcedVisit hs rfl zero_lt_one
  simp [p497Idle, WholeReference.bit]

end
#check _root_.verified
#print axioms verified
