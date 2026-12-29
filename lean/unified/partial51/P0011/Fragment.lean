import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: graph
-- IDS: def_I, def_J, arc_support, no_self_arc, job_outdegree, job_indegree,
-- assignment_count, job_depot_assignment, distinct_depot_children,
-- arc_assignment_endpoints, arc_assignment_continuity, pair_assignment,
-- load_capacity, load_recursion, energy_capacity, energy_from_depot_or_job,
-- energy_from_depot_or_visit, service_time_windows, service_after_arrival,
-- pickup_delivery_precedence, time_from_depot_or_job_lower,
-- time_from_depot_or_job_upper, arrival_order_bigM, arrival_order_pair,
-- customer_station_queue, objective
-- CLAIM: 固定一个请求、零个充电访问、一辆车。参考模型接受给定输入，
-- 路线 0→1→2→3 的公开方案可行且目标值为 1。
-- 原模型取 A={(0,1),(2,3)} 时，arc_support 与 job_outdegree 已矛盾。
-- 证明该原模型与实际参考模型的联合图不等价，并推广至任意满足这两条
-- 原式的隐藏提升模型。另证加入零距离弧 (1,2) 后原方案可行且价值为 1。
-- LINK: A 是原模型独立给定的输入，题面没有要求 A 包含全部合法组合。
-- 两个 A 都属于 I×J，距离及按 A 截断后的计费距离完全相同。
-- 以下逐项定义固定规模下的原模型，保留全部非空约束和原目标。
-- F 与 H 为空，涉及充电访问的专属全称约束为空真。
-- 两个作业同属一个客户站点。所有时间、能耗、载重变化、容量及 M 均为零，
-- 两个权重为 1，只有 (0,1) 的距离为 1，满足原输入的非负性和时间窗条件。
-- 结论针对允许上述独立弧集的原模型，不主张每种固定弧集都造成差异。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 800000

abbrev p11Par : Parameter := ⟨1, 0, 1⟩
abbrev P11N := N p11Par
abbrev P11Task := I p11Par × Bool
abbrev P11Arcs := P11N → P11N → Bool
abbrev P11Model :=
  ModelJudge.Model (Input p11Par) (Plan p11Par) (Value p11Par)

def p11Depot : P11N := .inl false
def p11Finish : P11N := .inl true
def p11Job (a : P11Task) : P11N := .inr (.inl a)
def p11Pickup : P11N := p11Job (0, false)
def p11Delivery : P11N := p11Job (0, true)

def p11Rank : P11N → ℕ
  | .inl false => 0
  | .inl true => 3
  | .inr (.inl (_, false)) => 1
  | .inr (.inl (_, true)) => 2
  | .inr (.inr c) => Fin.elim0 c

def p11At : ℕ → P11N
  | 0 => p11Depot
  | 1 => p11Pickup
  | 2 => p11Delivery
  | _ => p11Finish

theorem p11_nodes (i : P11N) :
    i = p11Depot ∨ i = p11Pickup ∨
    i = p11Delivery ∨ i = p11Finish := by
  rcases i with b | v
  · cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases v with a | c
    · rcases a with ⟨r, b⟩
      have hr : r = (0 : I p11Par) := Subsingleton.elim _ _
      subst r
      cases b
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Fin.elim0 c

theorem p11_rank_injective : Function.Injective p11Rank := by
  have h : Function.LeftInverse p11At p11Rank := by
    intro i
    rcases p11_nodes i with rfl | rfl | rfl | rfl <;> rfl
  exact h.injective

def p11Bit (b : Bool) : ℝ := if b then 1 else 0

def p11Drive (i j : P11N) : Bool :=
  decide (p11Rank i + 1 = p11Rank j)

def p11Before (i j : P11N) : Bool :=
  decide (p11Rank i < p11Rank j)

def p11Dist (i j : P11N) : ℝ :=
  if i = p11Depot ∧ j = p11Pickup then 1 else 0

-- keep=false 删除取货节点的唯一驶出弧。
def p11A (keep : Bool) (i j : P11N) : Bool :=
  if keep = false ∧ i = p11Pickup then false else p11Drive i j

def p11Data : Input p11Par where
  distance := p11Dist
  transit := fun _ _ => 0
  consumption := fun _ _ => 0
  service := fun _ => 0
  loadChange := fun _ => 0
  earliest := fun _ => 0
  latest := fun _ => 0
  loadCap := 0
  batteryCap := 0
  chargeTime := 0
  bigM := 0
  physicalCustomer := fun _ => 0
  physicalCharger := fun _ => 0
  distanceWeight := 1
  waitWeight := 1

def p11Plan : Plan p11Par where
  drives := p11Drive
  before := p11Before
  vehicle := fun _ _ => true
  load := fun _ => 0
  battery := fun _ => 0
  arrival := fun _ => 0
  start := fun _ => 0

theorem p11_forbidden (i j : P11N)
    (h : i = p11Finish ∨ j = p11Depot ∨ i = j) :
    p11Drive i j = false := by
  rcases h with h | h | h
  · subst i
    rcases p11_nodes j with rfl | rfl | rfl | rfl <;> rfl
  · subst j
    rcases p11_nodes i with rfl | rfl | rfl | rfl <;> rfl
  · subst j
    rcases p11_nodes i with rfl | rfl | rfl | rfl <;> rfl

theorem p11_arc_domain (keep : Bool) (i j : P11N)
    (h : p11A keep i j = true) :
    i ≠ p11Finish ∧ j ≠ p11Depot ∧ i ≠ j := by
  have hd : p11Drive i j = true := by
    unfold p11A at h
    split at h
    · contradiction
    · exact h
  have hn : ¬ (i = p11Finish ∨ j = p11Depot ∨ i = j) := by
    intro he
    have hf := p11_forbidden i j he
    rw [hd] at hf
    contradiction
  exact ⟨fun e => hn (Or.inl e),
    fun e => hn (Or.inr (Or.inl e)),
    fun e => hn (Or.inr (Or.inr e))⟩

theorem p11_arc_difference :
    p11A true p11Pickup p11Delivery = true ∧
    p11A false p11Pickup p11Delivery = false ∧
    p11Dist p11Pickup p11Delivery = 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem p11_one_car (v : ℝ) :
    (∑ _k : K p11Par, v) = v := by
  refine Finset.sum_eq_single (0 : K p11Par) ?_ ?_
  · intro k _ hk
    exact (hk (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem p11_out_sum (i j : P11N)
    (h : p11Rank i + 1 = p11Rank j) :
    (∑ k : P11N, p11Bit (p11Drive i k)) = 1 := by
  rw [Finset.sum_eq_single j]
  · simp [p11Bit, p11Drive, h]
  · intro k _ hk
    have hn : p11Rank i + 1 ≠ p11Rank k := by
      intro he
      exact hk (p11_rank_injective (he.symm.trans h))
    simp [p11Bit, p11Drive, hn]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem p11_in_sum (i j : P11N)
    (h : p11Rank i + 1 = p11Rank j) :
    (∑ k : P11N, p11Bit (p11Drive k j)) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [p11Bit, p11Drive, h]
  · intro k _ hk
    have hn : p11Rank k + 1 ≠ p11Rank j := by
      intro he
      exact hk (p11_rank_injective (Nat.add_right_cancel (he.trans h.symm)))
    simp [p11Bit, p11Drive, hn]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem p11_degrees (a : P11Task) :
    (∑ j : P11N, p11Bit (p11Drive (p11Job a) j)) = 1 ∧
    (∑ i : P11N, p11Bit (p11Drive i (p11Job a))) = 1 := by
  rcases a with ⟨r, b⟩
  have hr : r = (0 : I p11Par) := Subsingleton.elim _ _
  subst r
  cases b
  · exact ⟨p11_out_sum p11Pickup p11Delivery rfl,
      p11_in_sum p11Depot p11Pickup rfl⟩
  · exact ⟨p11_out_sum p11Delivery p11Finish rfl,
      p11_in_sum p11Pickup p11Delivery rfl⟩

theorem p11_unique_child {i j : P11N}
    (hi : p11Drive p11Depot i = true)
    (hj : p11Drive p11Depot j = true) : i = j := by
  simp [p11Drive] at hi hj
  exact p11_rank_injective (hi.symm.trans hj)

theorem p11_separation (i j : P11N) (hne : i ≠ j) :
    (1 : ℝ) + 1 ≤
      3 - p11Bit (p11Drive p11Depot i) -
        p11Bit (p11Drive p11Depot j) := by
  cases hi : p11Drive p11Depot i <;>
    cases hj : p11Drive p11Depot j
  · norm_num [p11Bit]
  · norm_num [p11Bit]
  · norm_num [p11Bit]
  · exact (hne (p11_unique_child hi hj)).elim

theorem p11_continuity (v : Bool) :
    (1 : ℝ) + p11Bit v - 1 ≤ 1 := by
  cases v <;> norm_num [p11Bit]

theorem p11_endpoints (v : Bool) :
    2 * p11Bit v ≤ (∑ _k : K p11Par, ((1 : ℝ) + 1)) := by
  rw [p11_one_car]
  cases v <;> norm_num [p11Bit]

theorem p11_order_pair (i j : P11N) (hne : i ≠ j) :
    p11Bit (p11Before i j) + p11Bit (p11Before j i) = 1 := by
  have hn : p11Rank i ≠ p11Rank j :=
    fun he => hne (p11_rank_injective he)
  rcases lt_or_gt_of_ne hn with h | h
  · simp [p11Bit, p11Before, h, not_lt_of_ge h.le]
  · simp [p11Bit, p11Before, h, not_lt_of_ge h.le]

-- 参考模型的弧约束在本实例上的数值化形式。
-- 三个命题参数分别保留两类电量上限及时间上限的原前件。
theorem p11_reference_arc (v : Bool) {U V W : Prop} :
    (0 : ℝ) + 0 - 0 * (1 - p11Bit v) ≤ 0 ∧
    2 * p11Bit v ≤ (∑ _k : K p11Par, ((1 : ℝ) + 1)) ∧
    (U → (0 : ℝ) ≤ 0 - 0 + 0 * (1 - p11Bit v)) ∧
    (V → (0 : ℝ) ≤ 0 - 0 + 0 * (1 - p11Bit v)) ∧
    (0 : ℝ) + 0 + 0 ≤ 0 + 0 * (1 - p11Bit v) ∧
    (W → (0 : ℝ) ≤ 0 + 0 + 0 + 0 * (1 - p11Bit v)) := by
  refine ⟨?_, p11_endpoints v, ?_, ?_, ?_, ?_⟩ <;> simp

theorem p11_reference_accepts :
    (WholeReference.model p11Par).accepts p11Data := by
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem p11_reference_feasible :
    (WholeReference.model p11Par).feasible p11Data p11Plan := by
  refine ⟨p11_forbidden, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨(p11_degrees a).1, (p11_degrees a).2, fun _ => le_rfl⟩
  · intro c
    exact Fin.elim0 c
  · intro i
    rcases i with a | c
    · refine ⟨?_, ?_, le_rfl, le_rfl⟩
      · exact (p11_one_car 1).trans (p11_degrees a).1.symm
      · exact le_of_eq (p11_one_car 1)
    · exact Fin.elim0 c
  · intro i j k
    constructor
    · intro h
      exact p11_separation (.inr i) (.inr j)
        (fun he => h (Sum.inr.inj he))
    · exact p11_continuity (p11Drive (.inr i) (.inr j))
  · intro i k
    rfl
  · intro i
    exact le_of_eq (zero_add (0 : ℝ))
  · intro i j _ _
    rcases p11_nodes i with rfl | rfl | rfl | rfl
    · exact p11_reference_arc (p11Drive p11Depot j)
    · exact p11_reference_arc (p11Drive p11Pickup j)
    · exact p11_reference_arc (p11Drive p11Delivery j)
    · exact p11_reference_arc (p11Drive p11Finish j)
  · intro i
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro i j
    refine ⟨?_, p11_order_pair i j⟩
    change (0 : ℝ) - 0 ≤ 0 * p11Bit (p11Before i j)
    simp
  · intro a b _ _
    change (0 : ℝ) *
      (p11Bit (p11Before (p11Job a) (p11Job b)) - 1) ≤ 0 - 0 - 0
    simp
  · intro a
    exact Fin.elim0 a

def p11Score (d : Input p11Par) (x : Plan p11Par)
    (dist : P11N → P11N → ℝ) : ℝ :=
  d.distanceWeight *
    (∑ i : P11N, ∑ j : P11N, dist i j * p11Bit (x.drives i j)) +
  d.waitWeight *
    (∑ i : Visit p11Par, (x.start (.inr i) - x.arrival (.inr i)))

theorem p11_distance_total :
    (∑ i : P11N, ∑ j : P11N,
      p11Dist i j * p11Bit (p11Drive i j)) = 1 := by
  rw [Finset.sum_eq_single p11Depot]
  · rw [Finset.sum_eq_single p11Pickup]
    · have he : p11Drive p11Depot p11Pickup = true := rfl
      simp [p11Dist, he, p11Bit]
    · intro j _ hj
      simp [p11Dist, hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    simp [p11Dist, hi]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem p11_cost :
    p11Score p11Data p11Plan p11Dist = 1 := by
  change (1 : ℝ) * (∑ i : P11N, ∑ j : P11N,
    p11Dist i j * p11Bit (p11Drive i j)) +
      1 * (∑ _i : Visit p11Par, ((0 : ℝ) - 0)) = 1
  rw [p11_distance_total]
  simp

theorem p11_reference_value :
    (WholeReference.model p11Par).value p11Data p11Plan = 1 := by
  exact p11_cost

theorem p11_reference_reachable :
    PlanGraph.Reachable (WholeReference.model p11Par)
      p11Data p11Plan 1 := by
  exact ⟨p11Plan, p11_reference_feasible, rfl, p11_reference_value⟩

-- 用零补项准确表示 J=N\{0} 和 I=N\{2n+1} 上的有限和。
def p11Out (r : P11Arcs) (i : P11N) : ℝ :=
  ∑ j : P11N, if j = p11Depot then 0 else p11Bit (r i j)

def p11In (r : P11Arcs) (j : P11N) : ℝ :=
  ∑ i : P11N, if i = p11Finish then 0 else p11Bit (r i j)

def p11Support (A r : P11Arcs) : Prop :=
  ∀ i j, A i j ≠ true → r i j = false

def p11Fragment (A r : P11Arcs) : Prop :=
  p11Support A r ∧
    ∀ a : P11Task, p11Out r (p11Job a) = 1

theorem p11_filtered_degrees (a : P11Task) :
    p11Out p11Drive (p11Job a) = 1 ∧
    p11In p11Drive (p11Job a) = 1 := by
  constructor
  · unfold p11Out
    rw [← (p11_degrees a).1]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hj : j = p11Depot
    · subst j
      have hf := p11_forbidden (p11Job a) p11Depot (Or.inr (Or.inl rfl))
      simp [hf, p11Bit]
    · simp [hj]
  · unfold p11In
    rw [← (p11_degrees a).2]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i = p11Finish
    · subst i
      have hf := p11_forbidden p11Finish (p11Job a) (Or.inl rfl)
      simp [hf, p11Bit]
    · simp [hi]

-- 原式的两个必要条件已经排除所有二元行驶记录。
-- 此处没有固定隐藏记录，也没有假设它等于参考方案。
theorem p11_fragment_impossible (r : P11Arcs)
    (h : p11Fragment (p11A false) r) : False := by
  have hz : ∀ j : P11N, r p11Pickup j = false := by
    intro j
    apply h.1 p11Pickup j
    simp [p11A]
  have ho : p11Out r p11Pickup = 1 := h.2 (0, false)
  simp [p11Out, hz, p11Bit] at ho

-- 任意原始提升类型均可，甚至不要求公开观察中能读出行驶记录。
theorem p11_all_lifts_excluded (m : P11Model)
    (hf : ∀ x : m.Raw p11Data, m.feasible p11Data x →
      ∃ r : P11Arcs, p11Fragment (p11A false) r) :
    ¬ PlanGraph.Equivalent (WholeReference.model p11Par) m := by
  intro he
  obtain ⟨x, hx, _, _⟩ :=
    (he.2 p11Data p11_reference_accepts p11Plan 1).mp
      p11_reference_reachable
  obtain ⟨r, hr⟩ := hf x hx
  exact p11_fragment_impossible r hr

-- 更一般地，仅保留 arc_support 并要求行驶记录忠实投影时，
-- 任何遗漏参考路线中一条弧的 A 都排除联合图等价。
theorem p11_missing_arc (A : P11Arcs) (m : P11Model)
    (hf : ∀ x : m.Raw p11Data, m.feasible p11Data x →
      ∃ r : P11Arcs, r = (m.observe p11Data x).drives ∧ p11Support A r)
    (hm : ∃ i j : P11N, p11Drive i j = true ∧ A i j = false) :
    ¬ PlanGraph.Equivalent (WholeReference.model p11Par) m := by
  intro he
  obtain ⟨x, hx, hp, _⟩ :=
    (he.2 p11Data p11_reference_accepts p11Plan 1).mp
      p11_reference_reachable
  obtain ⟨r, hr, hs⟩ := hf x hx
  obtain ⟨i, j, hd, ha⟩ := hm
  have hz := hs i j (by simp [ha])
  rw [hr, hp] at hz
  change p11Drive i j = false at hz
  rw [hd] at hz
  contradiction

-- 以下给出两个固定弧集下的完整原模型。
-- 原输入的实数符号限制及 valid_windows 单独列明。
def p11Valid (d : Input p11Par) : Prop :=
  (∀ i j : P11N, i ≠ p11Finish → j ≠ p11Depot →
    0 ≤ d.distance i j ∧ 0 ≤ d.transit i j ∧ 0 ≤ d.consumption i j) ∧
  (∀ i : P11N, 0 ≤ d.service i ∧ 0 ≤ d.earliest i ∧
    0 ≤ d.latest i ∧ d.earliest i ≤ d.latest i) ∧
  0 ≤ d.loadCap ∧ 0 ≤ d.batteryCap ∧ 0 ≤ d.chargeTime ∧
  0 ≤ d.bigM ∧ 0 ≤ d.distanceWeight ∧ 0 ≤ d.waitWeight

theorem p11_valid_data : p11Valid p11Data := by
  refine ⟨?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl,
    zero_le_one, zero_le_one⟩
  · intro i j _ _
    refine ⟨?_, le_rfl, le_rfl⟩
    change 0 ≤ p11Dist i j
    unfold p11Dist
    split
    · exact zero_le_one
    · exact le_rfl
  · intro i
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

def p11Bill (keep : Bool) (d : Input p11Par) (i j : P11N) : ℝ :=
  if p11A keep i j = true then d.distance i j else 0

theorem p11_same_billing (keep : Bool) :
    p11Bill keep p11Data = p11Dist := by
  funext i j
  change (if p11A keep i j = true then p11Dist i j else 0) =
    p11Dist i j
  by_cases h : i = p11Depot ∧ j = p11Pickup
  · rcases h with ⟨rfl, rfl⟩
    have hn : p11Depot ≠ p11Pickup := by decide
    have hd : p11Drive p11Depot p11Pickup = true := rfl
    simp [p11A, hn, hd]
  · simp [p11Dist, h]

-- F=∅，故 O∪F=O，允许出发的每个节点都是起点车场或作业。
-- 第二类电量上限仍在起点车场保留。所有弧递推均遍历 I×J，
-- 包括未选弧及不属于 A 的弧。
def p11Original (keep : Bool) : P11Model where
  Raw := fun _ => Plan p11Par
  accepts := p11Valid
  feasible := fun d x =>
    p11Fragment (p11A keep) x.drives ∧
    (∀ i : P11N, x.drives i i = false) ∧
    (∀ a : P11Task, p11In x.drives (p11Job a) = 1) ∧
    (∀ a : P11Task,
      (∑ k, p11Bit (x.vehicle (p11Job a) k)) =
        p11Out x.drives (p11Job a) ∧
      p11Out x.drives (p11Job a) ≤ 1) ∧
    (∀ a : P11Task, ∀ k,
      p11Bit (x.vehicle (p11Job a) k) ≤ p11Bit (x.vehicle p11Depot k)) ∧
    (∀ a b : P11Task, a ≠ b → ∀ k,
      (x.drives p11Depot (p11Job a) = true ∧
       x.drives p11Depot (p11Job b) = true) →
      p11Bit (x.vehicle (p11Job a) k) +
        p11Bit (x.vehicle (p11Job b) k) ≤ 1) ∧
    (∀ a b : P11Task, ∀ k,
      x.drives (p11Job a) (p11Job b) = true →
      p11Bit (x.vehicle (p11Job a) k) ≤
        p11Bit (x.vehicle (p11Job b) k)) ∧
    (∀ i : I p11Par, ∀ k,
      x.vehicle (p11Job (i, false)) k =
        x.vehicle (p11Job (i, true)) k) ∧
    (∀ a : P11Task,
      x.load (p11Job a) ≤ d.loadCap ∧
      x.arrival (p11Job a) ≤ x.start (p11Job a)) ∧
    (∀ i : I p11Par,
      x.start (p11Job (i, false)) + d.service (p11Job (i, false)) ≤
        x.arrival (p11Job (i, true))) ∧
    (∀ i j : P11N, i ≠ p11Finish → j ≠ p11Depot →
      let v := p11Bit (x.drives i j)
      let mt := d.bigM * (1 - v)
      let atime := x.start i + d.service i + d.transit i j
      2 * v ≤ (∑ k, (p11Bit (x.vehicle i k) + p11Bit (x.vehicle j k))) ∧
      x.load i + d.loadChange i - d.loadCap * (1 - v) ≤ x.load j ∧
      x.battery j ≤ x.battery i - d.consumption i j + mt ∧
      (i = p11Depot →
        x.battery j ≤ d.batteryCap - d.consumption i j + mt) ∧
      atime - mt ≤ x.arrival j ∧
      (j ≠ p11Finish → x.arrival j ≤ atime + mt)) ∧
    (∀ i : P11N, 0 ≤ x.load i ∧ 0 ≤ x.battery i ∧
      x.battery i ≤ d.batteryCap ∧ 0 ≤ x.arrival i ∧
      0 ≤ x.start i ∧ d.earliest i ≤ x.start i ∧
      x.start i ≤ d.latest i) ∧
    (∀ i j : P11N,
      x.arrival j - x.arrival i ≤ d.bigM * p11Bit (x.before i j) ∧
      (i ≠ j → p11Bit (x.before i j) + p11Bit (x.before j i) = 1)) ∧
    (∀ a b : P11Task, a ≠ b →
      d.physicalCustomer a = d.physicalCustomer b →
      x.start (p11Job a) + d.service (p11Job a) -
        d.bigM * (1 - p11Bit (x.before (p11Job a) (p11Job b))) ≤
          x.start (p11Job b))
  observe := fun _ x => x
  value := fun d x => p11Score d x (p11Bill keep d)
  sense := .min

theorem p11_original_arc (v : Bool) {U V : Prop} :
    2 * p11Bit v ≤ (∑ _k : K p11Par, ((1 : ℝ) + 1)) ∧
    (0 : ℝ) + 0 - 0 * (1 - p11Bit v) ≤ 0 ∧
    (0 : ℝ) ≤ 0 - 0 + 0 * (1 - p11Bit v) ∧
    (U → (0 : ℝ) ≤ 0 - 0 + 0 * (1 - p11Bit v)) ∧
    (0 : ℝ) + 0 + 0 - 0 * (1 - p11Bit v) ≤ 0 ∧
    (V → (0 : ℝ) ≤ 0 + 0 + 0 + 0 * (1 - p11Bit v)) := by
  refine ⟨p11_endpoints v, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem p11_job_injective : Function.Injective p11Job := by
  intro a b h
  unfold p11Job at h
  exact Sum.inl.inj (Sum.inr.inj h)

theorem p11_original_positive :
    (p11Original true).feasible p11Data p11Plan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i j hn
      change p11Drive i j = false
      cases h : p11Drive i j
      · rfl
      · exact (hn (by simp [p11A, h])).elim
    · intro a
      exact (p11_filtered_degrees a).1
  · intro i
    exact p11_forbidden i i (Or.inr (Or.inr rfl))
  · intro a
    exact (p11_filtered_degrees a).2
  · intro a
    exact ⟨(p11_one_car 1).trans (p11_filtered_degrees a).1.symm,
      le_of_eq (p11_filtered_degrees a).1⟩
  · intro a k
    exact le_rfl
  · intro a b hab k h
    have he : p11Job a = p11Job b :=
      p11_unique_child (i := p11Job a) (j := p11Job b) h.1 h.2
    exact (hab (p11_job_injective he)).elim
  · intro a b k _
    exact le_rfl
  · intro i k
    rfl
  · intro a
    exact ⟨le_rfl, le_rfl⟩
  · intro i
    exact le_of_eq (zero_add (0 : ℝ))
  · intro i j _ _
    exact p11_original_arc (p11Drive i j)
  · intro i
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro i j
    refine ⟨?_, p11_order_pair i j⟩
    change (0 : ℝ) - 0 ≤ 0 * p11Bit (p11Before i j)
    simp
  · intro a b _ _
    change (0 : ℝ) + 0 -
      0 * (1 - p11Bit (p11Before (p11Job a) (p11Job b))) ≤ 0
    simp

theorem p11_original_positive_value :
    (p11Original true).value p11Data p11Plan = 1 := by
  change p11Score p11Data p11Plan (p11Bill true p11Data) = 1
  rw [p11_same_billing]
  exact p11_cost

theorem p11_original_reachable :
    PlanGraph.Reachable (p11Original true) p11Data p11Plan 1 := by
  exact ⟨p11Plan, p11_original_positive, rfl, p11_original_positive_value⟩

theorem p11_original_empty :
    ¬ ∃ x : (p11Original false).Raw p11Data,
      (p11Original false).feasible p11Data x := by
  rintro ⟨x, hx⟩
  exact p11_fragment_impossible x.drives hx.1

theorem p11_direct_refutation :
    ¬ PlanGraph.Equivalent (WholeReference.model p11Par)
      (p11Original false) := by
  apply p11_all_lifts_excluded
  intro x hx
  exact ⟨x.drives, hx.1⟩

-- 同一公开输入存在两种合法弧集补全，原模型的联合图彼此不同。
theorem p11_completions_differ :
    ¬ PlanGraph.Equivalent (p11Original true) (p11Original false) := by
  intro he
  obtain ⟨x, hx, _, _⟩ :=
    (he.2 p11Data p11_valid_data p11Plan 1).mp p11_original_reachable
  exact p11_original_empty ⟨x, hx⟩

theorem verified :
    (∀ keep : Bool, ∀ i j : P11N, p11A keep i j = true →
      i ≠ p11Finish ∧ j ≠ p11Depot ∧ i ≠ j) ∧
    (∀ keep : Bool, (p11Original keep).accepts p11Data ∧
      p11Bill keep p11Data = p11Dist) ∧
    (p11A true p11Pickup p11Delivery = true ∧
      p11A false p11Pickup p11Delivery = false ∧
      p11Dist p11Pickup p11Delivery = 0) ∧
    (WholeReference.model p11Par).accepts p11Data ∧
    PlanGraph.Reachable (WholeReference.model p11Par)
      p11Data p11Plan 1 ∧
    PlanGraph.Reachable (p11Original true) p11Data p11Plan 1 ∧
    (¬ ∃ x : (p11Original false).Raw p11Data,
      (p11Original false).feasible p11Data x) ∧
    (¬ PlanGraph.Equivalent (WholeReference.model p11Par)
      (p11Original false)) ∧
    (¬ PlanGraph.Equivalent (p11Original true) (p11Original false)) ∧
    (∀ m : P11Model,
      (∀ x : m.Raw p11Data, m.feasible p11Data x →
        ∃ r : P11Arcs, p11Fragment (p11A false) r) →
      ¬ PlanGraph.Equivalent (WholeReference.model p11Par) m) ∧
    (∀ A : P11Arcs, ∀ m : P11Model,
      (∀ x : m.Raw p11Data, m.feasible p11Data x →
        ∃ r : P11Arcs,
          r = (m.observe p11Data x).drives ∧ p11Support A r) →
      (∃ i j : P11N, p11Drive i j = true ∧ A i j = false) →
      ¬ PlanGraph.Equivalent (WholeReference.model p11Par) m) := by
  exact ⟨p11_arc_domain,
    fun keep => ⟨p11_valid_data, p11_same_billing keep⟩,
    p11_arc_difference,
    p11_reference_accepts,
    p11_reference_reachable,
    p11_original_reachable,
    p11_original_empty,
    p11_direct_refutation,
    p11_completions_differ,
    p11_all_lifts_excluded,
    p11_missing_arc⟩

end
#check _root_.verified
#print axioms verified
