import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: f_regions, f_inout, f_init, f_counts, f_G, f_Fin, f_Q_update, f_accounting, f_nonneg, f_obj, f_obj_sample, f_no_intersection_avg
-- CLAIM: 四节点、十二条有向道路、两个区域、两秒、一个样本、控制间隔两秒。仅首秒产生一辆车。
-- 参考模型接受此输入，恒取动作一的策略可行且目标为 1/2。冻结原式的任何可行提升均有目标至多 1/4。
-- 因此所有满足所列原式片段的模型均与参考模型的公开策略及目标联合图不等价。
-- LINK: 节点和道路从零编号，所有节点均为起点，完整有向图的各道路长度、车道数、容量、自由行驶时间及速度均为一。
-- 两区域各有两个节点，互为唯一邻居，中心距离为一。H=T=2，起点编号为节点编号，倍率和基准率均为一。
-- 初相为节点编号模四，轮转为模四加一，黄灯和全红各一秒，最短绿灯两秒，最长绿灯三秒。
-- 样本为节点零至节点一的直达行程，其余到达均为零，属于公开输入域，参考需求质量严格为正。
-- 原式按 Te={1,2} 累计，参考 tick 仅在第二秒末采样。证明保留原式的隐藏计数、在途集合及放行量，
-- 由初始空路网及行驶结束定义推出第一秒末无排队，由车辆账目限制第二秒末排队。
-- 仅使用必要片段，未补写其余信号、随机过程和策略约束，结论对加入这些约束的所有忠实提升仍成立。

open scoped BigOperators
open WholeReference

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

abbrev p364Params : Parameter := ⟨4, 12, 2, 2, 1⟩

def p364Road (u v : Node p364Params) : Edge p364Params :=
  ⟨(3 * u.val + ((v.val + 4 - u.val) % 4 - 1)) % 12,
    Nat.mod_lt _ (by decide)⟩

def p364Input : Input p364Params where
  src := fun e => ⟨(e.val / 3) % 4, Nat.mod_lt _ (by decide)⟩
  dst := fun e => ⟨(e.val / 3 + e.val % 3 + 1) % 4, Nat.mod_lt _ (by decide)⟩
  length := fun _ => 1
  lanes := fun _ => 1
  travel := fun _ => 1
  capacity := fun _ => 1
  green := fun e => ⟨(e.val / 3) % 4, Nat.mod_lt _ (by decide)⟩
  group := fun v => ⟨(v.val / 2) % 2, Nat.mod_lt _ (by decide)⟩
  position := fun v => if v.val < 2 then (0, 0) else (1, 0)
  neighbors := 1
  controlInterval := 2
  minGreen := 2
  maxGreen := 3
  periodic := 2
  yellow := 1
  red := 1
  baseRate := 1
  multiplier := fun _ => 1
  route := fun u v => if u = v then [] else [p364Road u v]
  journeys := fun _ t => if t.val = 0 then [[0]] else []
  draws := fun _ _ _ => 0

def p364Policy : Policy p364Params := fun _ _ _ _ => true

theorem p364Endpoints :
    ∀ u v : Node p364Params, u ≠ v →
      p364Input.src (p364Road u v) = u ∧
      p364Input.dst (p364Road u v) = v := by
  decide

theorem p364FoldLower (es : RoadList p364Params) (a : ℝ) :
    a ≤ (es.map p364Input.length).foldl (· + ·) a := by
  induction es generalizing a with
  | nil => exact le_rfl
  | cons e es ih =>
    change a ≤ (es.map p364Input.length).foldl (· + ·) (a + 1)
    exact le_trans (le_add_of_nonneg_right zero_le_one) (ih (a + 1))

theorem p364Routes (u v : Node p364Params) (huv : u ≠ v) :
    links p364Input u v (p364Input.route u v) ∧
    shortest p364Input (p364Input.route u v) := by
  have hr : p364Input.route u v = [p364Road u v] := by
    change (if u = v then [] else [p364Road u v]) = [p364Road u v]
    rw [if_neg huv]
  rw [hr]
  have hl : links p364Input u v [p364Road u v] := by
    change p364Input.src (p364Road u v) = u ∧
      p364Input.dst (p364Road u v) = v
    exact p364Endpoints u v huv
  refine ⟨hl, u, v, huv, hl, ?_⟩
  intro s hs
  cases s with
  | nil =>
    change u = v at hs
    exact (huv hs).elim
  | cons e es =>
    change (0 : ℝ) + 1 ≤
      (es.map p364Input.length).foldl (· + ·) (0 + 1)
    exact p364FoldLower es (0 + 1)

theorem p364ShapePositive (o : Node p364Params) (t : ℕ) :
    0 < shape p364Params o t := by
  have h (x y : ℝ) :
      0 < 1 + 0.23 * Real.sin x + 0.13 * Real.sin y := by
    have h23 : (0.23 : ℝ) = 23 / 100 := by norm_num
    have h13 : (0.13 : ℝ) = 13 / 100 := by norm_num
    rw [h23, h13]
    linarith [Real.neg_one_le_sin x, Real.neg_one_le_sin y]
  unfold shape
  exact h _ _

theorem p364MeanPositive (o : Node p364Params) (t : ℕ) :
    0 < poissonMean p364Input o t := by
  have hs : 0 < ∑ u : Fin p364Params.seconds, shape p364Params o u.val :=
    Finset.sum_pos (fun u _ => p364ShapePositive o u.val)
      ⟨0, Finset.mem_univ _⟩
  have ht : 0 < (p364Params.seconds : ℝ) :=
    Nat.cast_pos.mpr (by decide)
  have hb : 0 < p364Input.baseRate := zero_lt_one
  have hm : 0 < p364Input.multiplier o := zero_lt_one
  unfold poissonMean
  exact div_pos (mul_pos (mul_pos hb hm) (p364ShapePositive o t))
    (div_pos hs ht)

theorem p364MassPositive (ep : Episode p364Params)
    (t : Fin p364Params.seconds) :
    0 < demandMass p364Input ep t := by
  have hd : 0 < ((p364Params.nodes - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by decide)
  have hp (n : ℕ) (m : ℝ) (hm : 0 < m) :
      0 < m ^ n * Real.exp (-m) / (n.factorial : ℝ) *
        (1 / ((p364Params.nodes - 1 : ℕ) : ℝ)) ^ n := by
    exact mul_pos
      (div_pos (mul_pos (pow_pos hm n) (Real.exp_pos (-m)))
        (Nat.cast_pos.mpr (Nat.factorial_pos n)))
      (pow_pos (div_pos zero_lt_one hd) n)
  unfold demandMass
  refine Finset.prod_pos ?_
  intro o _
  exact hp _ _ (p364MeanPositive o t.val)

theorem p364Valid : WholeReference.valid p364Input := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, zero_lt_one,
    fun _ => zero_lt_one, p364Routes, ?_, p364MassPositive, ?_⟩
  · intro e
    exact ⟨zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩
  · intro ep t r hr
    change r ∈ (if t.val = 0 then
      ([[0]] : List (RoadList p364Params)) else []) at hr
    by_cases ht : t.val = 0
    · simp [ht] at hr
      exact ⟨0, 1, by decide, hr⟩
    · simp [ht] at hr
  · intro ep t a
    exact ⟨le_rfl, zero_lt_one⟩

def p364Prefix (n : ℕ) : State p364Params :=
  ((List.finRange p364Params.seconds).take n).foldl
    (tick p364Input p364Policy 0) (WholeReference.init p364Params)

def p364Count (n : ℕ) : ℕ := if n = 0 then 0 else 1

-- 直接计算实际参考递推的三个前缀，逐路核对容量、占用及外部积压。
theorem p364PrefixData :
    ∀ k : Fin 3,
      (p364Prefix k.val).created = p364Count k.val ∧
      (p364Prefix k.val).finished = 0 ∧
      (∀ e, occupied (p364Prefix k.val) e ≤ p364Input.capacity e) ∧
      (∀ e, occupied (p364Prefix k.val) e =
        if e = 0 then p364Count k.val else 0) ∧
      (∀ e, ((p364Prefix k.val).outside e).length = 0) := by
  decide

theorem p364PrefixInvariant (k : Fin 3) :
    invariant p364Input (p364Prefix k.val) := by
  obtain ⟨hc, hf, hcap, ho, hb⟩ := p364PrefixData k
  refine ⟨hcap, ?_⟩
  simp [hc, hf, ho, hb]

theorem p364Feasible :
    (WholeReference.model p364Params).feasible p364Input p364Policy := by
  intro ep n hn
  have he : ep = 0 := Subsingleton.elim _ _
  subst ep
  exact p364PrefixInvariant ⟨n, Nat.lt_succ_of_le hn⟩

-- 第二秒末唯一车辆已由在途转入零号道路的队列。
theorem p364FinalQueue :
    ∀ e : Edge p364Params,
      ((run p364Input p364Policy 0).queue e).length =
        if e = 0 then 1 else 0 := by
  decide

theorem p364Sampled :
    (run p364Input p364Policy 0).sampled = 1 := by
  change 0 + (∑ e : Edge p364Params,
    ((run p364Input p364Policy 0).queue e).length) = 1
  simp [p364FinalQueue]

theorem p364ReferenceValue :
    (WholeReference.model p364Params).value p364Input p364Policy =
      (1 : ℝ) / 2 := by
  change (∑ ep : Fin 1, ((run p364Input p364Policy ep).sampled : ℝ)) /
    ((2 : ℕ) : ℝ) = (1 : ℝ) / 2
  rw [Fin.sum_univ_succ, p364Sampled]
  norm_num

-- 从实际公开行程样本读取各起点的到达数，采用与 demandMass 一致的首段起点。
def p364Arrivals (t : Fin 2) (o : Node p364Params) : ℕ :=
  ((p364Input.journeys 0 t).filter
    (fun r => decide (r.head?.map p364Input.src = some o))).length

theorem p364ArrivalData :
    (∀ o : Node p364Params,
      p364Arrivals 0 o = if o = 0 then 1 else 0) ∧
    (∀ o : Node p364Params, p364Arrivals 1 o = 0) := by
  decide

-- 按 f_regions、f_inout 和 f_obj 原样写出每个评估时刻的三级求和。
def p364Total (q : Edge p364Params → ℕ) : ℕ :=
  ∑ a : Agent p364Params,
    ∑ v in Finset.univ.filter (fun v => p364Input.group v = a),
      ∑ e in Finset.univ.filter (fun e => p364Input.dst e = v), q e

theorem p364Gather {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (q : ι → ℕ) :
    (∑ k : κ, ∑ i in Finset.univ.filter (fun i => f i = k), q i) =
      ∑ i, q i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem p364TotalEq (q : Edge p364Params → ℕ) :
    p364Total q = ∑ e, q e := by
  unfold p364Total
  exact (p364Gather p364Input.group
    (fun v => ∑ e in Finset.univ.filter
      (fun e => p364Input.dst e = v), q e)).trans
        (p364Gather p364Input.dst q)

-- 单样本必要片段。moving 为初始在途集合，fin 和 rel 为第零秒计数，
-- occ、completed 和 b 为终点计数。队列更新用非负整数上的移项等式表达。
-- 其余未用时间分量和约束可以在完整提升中继续存在。
def p364Fragment (z : ℝ) : Prop :=
  ∃ q m : Fin 3 → Edge p364Params → ℕ,
  ∃ moving : Edge p364Params → Finset (ℕ × ℕ),
  ∃ fin rel occ : Edge p364Params → ℕ,
  ∃ g : Fin 3 → ℕ,
  ∃ completed : ℕ,
  ∃ b : Node p364Params → ℕ,
    (∀ e, q 0 e = 0 ∧ m 0 e = 0) ∧
    (∀ e, m 0 e = (moving e).card) ∧
    (∀ e, fin e = ((moving e).filter (fun w => w.2 ≤ 1)).card) ∧
    (∀ e, q 1 e + rel e = q 0 e + fin e) ∧
    (∀ e, occ e = q 2 e + m 2 e) ∧
    g 0 = 0 ∧
    g 1 = g 0 + (∑ o, p364Arrivals 0 o) ∧
    g 2 = g 1 + (∑ o, p364Arrivals 1 o) ∧
    g 2 = completed + (∑ e, occ e) + (∑ o, b o) ∧
    z = ((p364Total (q 1) + p364Total (q 2) : ℕ) : ℝ) / 4

theorem p364OriginalBound (z : ℝ) (h : p364Fragment z) :
    z ≤ (1 : ℝ) / 4 := by
  obtain ⟨q, m, moving, fin, rel, occ, g, completed, b,
    hi, hm, hfin, hq, ho, hg0, hg1, hg2, ha, hz⟩ := h
  have hfirst : ∀ e, q 1 e = 0 := by
    intro e
    have hcard : (moving e).card = 0 :=
      (hm e).symm.trans (hi e).2
    have hempty : moving e = ∅ := Finset.card_eq_zero.mp hcard
    apply le_antisymm _ (Nat.zero_le _)
    calc
      q 1 e ≤ q 1 e + rel e := Nat.le_add_right _ _
      _ = q 0 e + fin e := hq e
      _ = 0 := by simp [(hi e).1, hfin e, hempty]
  have hsumFirst : (∑ e, q 1 e) = 0 :=
    Finset.sum_eq_zero (fun e _ => hfirst e)
  obtain ⟨hn0, hn1⟩ := p364ArrivalData
  have hgenerated : g 2 = 1 := by
    simp [hg2, hg1, hg0, hn0, hn1]
  have hqueueOcc : (∑ e, q 2 e) ≤ ∑ e, occ e := by
    refine Finset.sum_le_sum ?_
    intro e _
    rw [ho e]
    exact Nat.le_add_right _ _
  have hsumSecond : (∑ e, q 2 e) ≤ 1 := by
    calc
      (∑ e, q 2 e) ≤ ∑ e, occ e := hqueueOcc
      _ ≤ completed + (∑ e, occ e) := Nat.le_add_left _ _
      _ ≤ completed + (∑ e, occ e) + (∑ o, b o) := Nat.le_add_right _ _
      _ = g 2 := ha.symm
      _ = 1 := hgenerated
  have hcast : ((∑ e, q 2 e : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hsumSecond
  rw [Nat.cast_one] at hcast
  rw [hz, p364TotalEq (q 1), p364TotalEq (q 2), hsumFirst, zero_add]
  exact div_le_div_of_nonneg_right hcast (by norm_num)

theorem verified :
    (WholeReference.model p364Params).accepts p364Input ∧
    PlanGraph.Reachable (WholeReference.model p364Params)
      p364Input p364Policy ((1 : ℝ) / 2) ∧
    ∀ candidate : ModelJudge.Model
        (Input p364Params) (Plan p364Params) (Value p364Params),
      (∀ x : candidate.Raw p364Input,
        candidate.feasible p364Input x →
          p364Fragment (candidate.value p364Input x)) →
      ¬ PlanGraph.Equivalent (WholeReference.model p364Params) candidate := by
  have hr : PlanGraph.Reachable (WholeReference.model p364Params)
      p364Input p364Policy ((1 : ℝ) / 2) :=
    ⟨p364Policy, p364Feasible, rfl, p364ReferenceValue⟩
  refine ⟨p364Valid, hr, ?_⟩
  intro candidate hfragment hequiv
  obtain ⟨x, hx, _, hv⟩ :=
    (hequiv.2 p364Input p364Valid p364Policy ((1 : ℝ) / 2)).mp hr
  have hbound := p364OriginalBound _ (hfragment x hx)
  rw [hv] at hbound
  norm_num at hbound

end
#check _root_.verified
#print axioms verified
