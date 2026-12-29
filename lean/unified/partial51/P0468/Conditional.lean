import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

-- TYPE: transfer
-- IDS: primitives, lp, xtheta_def, D_def, stability, workload, objective, submission, limit_flows
-- CLAIM: 对参考模型的整个长期分支证明公开流量必为 LP 可行点，公开值恰为其收益。
-- 在二类二服务器、到达率均为 1、服务率均为 2、松弛量 1/2 的网络上，
-- 给出联合时钟的充分条件，构造可观测的立即开工策略，证明其参考收益为 3/8，
-- 而反对角可行流量收益为 10/8。任何满足原稿最优流量条款的模型均不能接受此前者。
-- LINK: 原稿 xtheta_def 与 limit_flows 要求存在同一个 LP 最优解作为公开极限流量。
-- 参考联合分支只要求可观测性、物理合法性、稳定性、工作量及实际极限。
-- 下述联合时钟条件明确列出到达矩、末次到达标记概率及服务与下一次合并到达的耦合。
-- 条件不包含参考可行性、完成数期望或最优性。证明没有构造完整的无限随机过程及独立收益噪声，
-- 故数值见证为条件转移定理，不断言无条件的整图不等价。网络尺寸及各数值属于公开方形网络范围。

open MeasureTheory Filter
open LearningQueues.JointInput
open LearningQueues.JointInput.Revenue
open scoped BigOperators Topology

noncomputable section

set_option maxHeartbeats 800000

theorem q468_joint_flow
    {p : LearningQueues.Parameter} {d : LearningQueues.Input p}
    {Ω : Type} [MeasurableSpace Ω] {x : Process d Ω}
    (r : Run x) (f : LearningQueues.Flow p)
    (hs : stable r) (hw : workload r) (hl : lineLimits r f) :
    LearningQueues.validFlow d d.epsilon f := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    apply ge_of_tendsto (hl i j)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_nonneg
      (integral_nonneg (fun _ => Nat.cast_nonneg _)) ht.le
  · intro i
    obtain ⟨b, hb⟩ := hs i
    have hsum :
        Tendsto (fun t : ℝ => ∑ j, expected r i j t / t)
          atTop (𝓝 (∑ j, f i j)) := by
      apply tendsto_finset_sum
      intro j _
      exact hl i j
    have hzero :
        Tendsto (fun t : ℝ =>
          (d.arrival i * t - ∑ j, expected r i j t) / t)
          atTop (𝓝 0) :=
      hb.div_atTop tendsto_id
    have hc :
        Tendsto (fun _ : ℝ => d.arrival i) atTop (𝓝 (d.arrival i)) :=
      tendsto_const_nhds
    have hrow :
        Tendsto (fun t : ℝ => ∑ j, expected r i j t / t)
          atTop (𝓝 (d.arrival i - 0)) := by
      apply (hc.sub hzero).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      change d.arrival i -
        (d.arrival i * t - ∑ j, expected r i j t) / t =
          ∑ j, expected r i j t / t
      rw [sub_div, mul_div_assoc, div_self ht.ne', mul_one,
        sub_sub_cancel, Finset.sum_div]
    have he := tendsto_nhds_unique hsum hrow
    rw [sub_zero] at he
    exact he
  · intro j
    have hsum :
        Tendsto (fun t : ℝ => ∑ i, expected r i j t / t)
          atTop (𝓝 (∑ i, f i j)) := by
      apply tendsto_finset_sum
      intro i _
      exact hl i j
    apply le_of_tendsto hsum
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Finset.sum_div]
    have h := div_le_div_of_nonneg_right (hw j t ht.le) ht.le
    rw [mul_comm t (d.service j - d.epsilon), mul_div_assoc,
      div_self ht.ne', mul_one] at h
    exact h

theorem q468_reference_projection
    {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (a : WholeReference.Plan p) (v : ℝ)
    (ht : d.horizon = none)
    (hr : PlanGraph.Reachable (WholeReference.model p) d a v) :
    ∃ f : LearningQueues.Flow p.network,
      a.limits = some f ∧
      LearningQueues.validFlow d.original d.original.epsilon f ∧
      v = LearningQueues.rewardRate d.original f ∧
      (d.joint = none →
        ∀ y, LearningQueues.validFlow d.original d.original.epsilon y →
          LearningQueues.rewardRate d.original y ≤
            LearningQueues.rewardRate d.original f) := by
  change ∃ z : WholeReference.Raw d,
    WholeReference.feasible d z ∧
    WholeReference.observe d z = a ∧ WholeReference.value d z = v at hr
  obtain ⟨z, hz, ha, hv⟩ := hr
  subst a
  subst v
  cases z with
  | inl f =>
    change d.joint = none ∧ d.horizon = none ∧
      (LearningQueues.model p.network).feasible d.original f at hz
    exact ⟨f, rfl, hz.2.2.1, rfl, fun _ => hz.2.2.2.2.2⟩
  | inr z =>
    obtain ⟨e, r⟩ := z
    change WholeReference.jointOK d e r at hz
    obtain ⟨hj, _, hs, hw, hlim⟩ := hz
    cases hf : r.limits with
    | none =>
      rw [ht, hf] at hlim
      exact False.elim hlim
    | some f =>
      rw [ht, hf] at hlim
      have hl : lineLimits r.trace f ∧
          longRun r.trace (LearningQueues.rewardRate d.original f) := hlim
      refine ⟨f, ?_, q468_joint_flow r.trace f hs hw hl.1, ?_, ?_⟩
      · exact hf
      · simp only [WholeReference.value, ht, hf]
      · intro hnone
        rw [hnone] at hj
        cases hj

def q468_original_fragment
    {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (a : WholeReference.Plan p) : Prop :=
  ∃ f xθ : LearningQueues.Flow p.network,
    a.limits = some f ∧
    (∀ i j, f i j = xθ i j) ∧
    LearningQueues.validFlow d.original d.original.epsilon xθ ∧
    ∀ y : LearningQueues.Flow p.network,
      LearningQueues.validFlow d.original d.original.epsilon y →
      LearningQueues.rewardRate d.original y ≤
        LearningQueues.rewardRate d.original xθ

def q468_preserves_fragment
    {p : WholeReference.Parameter}
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p)) : Prop :=
  ∀ (d : WholeReference.Input p) (z : m.Raw d),
    d.horizon = none → m.feasible d z →
    q468_original_fragment d (m.observe d z)

theorem q468_exclusion
    {p : WholeReference.Parameter}
    {d : WholeReference.Input p} {a : WholeReference.Plan p}
    {f y : LearningQueues.Flow p.network}
    (ha : a.limits = some f)
    (hy : LearningQueues.validFlow d.original d.original.epsilon y)
    (hgap : LearningQueues.rewardRate d.original f <
      LearningQueues.rewardRate d.original y) :
    ¬ q468_original_fragment d a := by
  rintro ⟨g, xθ, hg, he, _, hmax⟩
  have hgf : g = f := Option.some.inj (hg.symm.trans ha)
  have hgx : g = xθ := by
    funext i j
    exact he i j
  have hxf : xθ = f := hgx.symm.trans hgf
  have hle := hmax y hy
  rw [hxf] at hle
  exact (not_le_of_gt hgap) hle

def q468_network : LearningQueues.Parameter := ⟨2, 5⟩

def q468_parameter (Ω : Type) [m : MeasurableSpace Ω] :
    WholeReference.Parameter :=
  ⟨q468_network, Ω, m⟩

def q468_route (u v : ℝ) : LearningQueues.Flow q468_network :=
  fun i j =>
    let w := if i.val = 0 then u else v
    if j.val = 0 then w else 1 - w

def q468_catalogue :
    LearningQueues.A q468_network → LearningQueues.Flow q468_network :=
  fun a =>
    match a.val with
    | 0 => q468_route 1 0
    | 1 => q468_route 0 1
    | 2 => q468_route 0 (1 / 2)
    | 3 => q468_route (1 / 2) 0
    | 4 => q468_route 1 (1 / 2)
    | _ => q468_route (1 / 2) 1

def q468_theta : LearningQueues.Flow q468_network :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then 1 / 8 else 3 / 8
    else
      if j.val = 0 then 7 / 8 else 2 / 8

def q468_data : LearningQueues.Input q468_network where
  algo := .ucb
  arrival := fun _ => 1
  service := fun _ => 2
  epsilon := 1 / 2
  alpha := 1000
  beta := 2
  hzero := 8
  trueMean := q468_theta
  basic := q468_catalogue
  tie := fun _ _ s => if h : s.Nonempty then s.min' h else 0

def q468_diagonal : LearningQueues.Flow q468_network :=
  fun i j => if i = j then 1 else 0

def q468_opposite : LearningQueues.Flow q468_network :=
  fun i j => if i = j then 0 else 1

theorem q468_opposite_valid :
    LearningQueues.validFlow q468_data q468_data.epsilon q468_opposite := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold q468_opposite
    split <;> norm_num
  · change ∀ i : Fin 2, (∑ j : Fin 2, q468_opposite i j) = 1
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two, q468_opposite, Fin.ext_iff]
  · change ∀ j : Fin 2, (∑ i : Fin 2, q468_opposite i j) ≤
      (2 : ℝ) - 1 / 2
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two, q468_opposite, Fin.ext_iff]

theorem q468_diagonal_value :
    LearningQueues.rewardRate q468_data q468_diagonal = 3 / 8 := by
  change (∑ i : Fin 2, ∑ j : Fin 2,
    q468_theta i j * q468_diagonal i j) = (3 : ℝ) / 8
  norm_num [Fin.sum_univ_two, q468_theta, q468_diagonal, Fin.ext_iff]

theorem q468_opposite_value :
    LearningQueues.rewardRate q468_data q468_opposite = 10 / 8 := by
  change (∑ i : Fin 2, ∑ j : Fin 2,
    q468_theta i j * q468_opposite i j) = (10 : ℝ) / 8
  norm_num [Fin.sum_univ_two, q468_theta, q468_opposite, Fin.ext_iff]

theorem q468_gap :
    LearningQueues.rewardRate q468_data q468_diagonal <
      LearningQueues.rewardRate q468_data q468_opposite := by
  rw [q468_diagonal_value, q468_opposite_value]
  norm_num

variable {Ω : Type} [MeasurableSpace Ω]

def q468_input
    (e : WholeReference.Environment (q468_parameter Ω) q468_data) :
    WholeReference.Input (q468_parameter Ω) :=
  ⟨q468_data, some e, none⟩

theorem q468_accepted
    (e : WholeReference.Environment (q468_parameter Ω) q468_data)
    (hn : WholeReference.validNoise e) :
    (WholeReference.model (q468_parameter Ω)).accepts (q468_input e) := by
  change 0 < (2 : ℕ) ∧ 0 ≤ (1 : ℝ) / 2 ∧
    (∀ i j, 0 ≤ q468_theta i j ∧ q468_theta i j ≤ 1) ∧
    WholeReference.validNoise e ∧
    ∀ t : ℝ, none = some t → 0 < t
  refine ⟨by decide, by norm_num, ?_, hn, ?_⟩
  · intro i j
    unfold q468_theta
    split <;> split <;> norm_num
  · intro t h
    cases h

-- 仅用到达时刻定义末次到达类型事件，不引用开工、离开或策略状态。
def q468_last (x : Process q468_data Ω)
    (i : LearningQueues.I q468_network) (t : ℝ) : Set Ω :=
  {ω | ∃ n : ℕ, x.arrival i n ω ≤ t ∧
    ∀ j k, x.arrival j k ω ≤ x.arrival i n ω ∨ t < x.arrival j k ω}

theorem q468_last_measurable (x : Process q468_data Ω)
    (i : LearningQueues.I q468_network) (t : ℝ) :
    MeasurableSet (q468_last x i t) := by
  have hset :
      q468_last x i t =
        ⋃ n : ℕ, {ω | x.arrival i n ω ≤ t} ∩
          (⋂ j : LearningQueues.I q468_network, ⋂ k : ℕ,
            {ω | x.arrival j k ω ≤ x.arrival i n ω} ∪
            {ω | t < x.arrival j k ω}) := by
    ext ω
    simp only [q468_last, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
  rw [hset]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.inter
  · exact measurableSet_le (x.arrivalMeas i n) measurable_const
  · apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro k
    exact (measurableSet_le (x.arrivalMeas j k) (x.arrivalMeas i n)).union
      (measurableSet_lt measurable_const (x.arrivalMeas j k))

def q468_busy_mass (t : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * t))) / 2

-- 同一概率空间上，每次服务历时恰好为该次到达至下一次合并到达的间隔。
-- 这是跨族相依的特定条件，未要求把两族改成相互独立。
structure Q468Clock (x : Process q468_data Ω) : Prop where
  nextEvent :
    ∀ᵐ ω ∂x.law, ∀ i n,
      IsLeast
        {s : ℝ | x.arrival i n ω < s ∧
          ∃ j k, x.arrival j k ω = s}
        (x.arrival i n ω + x.duration i n ω)
  arrivalMoment :
    ∀ i t, 0 ≤ t →
      Integrable (fun ω => (x.count i t ω : ℝ)) x.law ∧
      (∫ ω, (x.count i t ω : ℝ) ∂x.law) = t
  lastMark :
    ∀ i t, 0 ≤ t →
      (x.law (q468_last x i t)).toReal = q468_busy_mass t

def q468_dispatch (x : Process q468_data Ω) :
    Dispatch q468_network Ω :=
  fun i n ω => some ⟨i, n, x.arrival i n ω⟩

theorem q468_physical
    (x : Process q468_data Ω) (hc : Q468Clock x) :
    physical x (q468_dispatch x) := by
  filter_upwards [x.paths, hc.nextEvent] with ω hp hn
  intro i n z hz
  have he : (⟨i, n, x.arrival i n ω⟩ : Start q468_network) = z :=
    Option.some.inj hz
  subst z
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i' n' z' hz' hj hk
    have he' : (⟨i', n', x.arrival i' n' ω⟩ : Start q468_network) = z' :=
      Option.some.inj hz'
    subst z'
    exact ⟨hj, hk⟩
  · intro k hk
    change n = k + 1 at hk
    subst n
    refine ⟨i, k, ⟨i, k, x.arrival i k ω⟩, rfl, rfl, rfl, ?_⟩
    exact (hn i k).2 ⟨((hp i).2.1 k).2, i, k + 1, rfl⟩

theorem q468_off_count
    (x : Process q468_data Ω)
    (i j : LearningQueues.I q468_network) (hij : i ≠ j)
    (t : ℝ) (ω : Ω) :
    count x (q468_dispatch x) i j t ω = 0 := by
  classical
  unfold count
  have he :
      (Finset.range (x.count i t ω)).filter
        (fun n => completed x (q468_dispatch x) i j n t ω) = ∅ := by
    ext n
    constructor
    · intro h
      obtain ⟨z, hz, hserver, _, _⟩ := (Finset.mem_filter.mp h).2
      have hstart :
          (⟨i, n, x.arrival i n ω⟩ : Start q468_network) = z :=
        Option.some.inj hz
      subst z
      exact False.elim (hij hserver)
    · simp
  rw [he, Finset.card_empty]

-- 路径恒等式：同类型服务器上，除末次合并到达可能仍在服务外，其余均已完成。
theorem q468_diagonal_count
    (x : Process q468_data Ω) (hc : Q468Clock x)
    (i : LearningQueues.I q468_network) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => (count x (q468_dispatch x) i i t ω : ℝ)) =ᵐ[x.law]
      (fun ω => (x.count i t ω : ℝ) -
        (q468_last x i t).indicator (fun _ => (1 : ℝ)) ω) := by
  classical
  filter_upwards [x.paths, hc.nextEvent] with ω hp hn
  have hmono : StrictMono (fun k => x.arrival i k ω) :=
    strictMono_nat_of_lt_succ (fun k => ((hp i).2.1 k).2)
  have hmem : ∀ k,
      k ∈ Finset.range (x.count i t ω) ↔ x.arrival i k ω ≤ t := by
    intro k
    rw [Finset.mem_range]
    exact (hp i).2.2.2 t ht k
  have hfinish : ∀ k,
      completed x (q468_dispatch x) i i k t ω ↔
        x.arrival i k ω + x.duration i k ω ≤ t := by
    intro k
    constructor
    · rintro ⟨z, hz, _, _, hle⟩
      have he :
          (⟨i, k, x.arrival i k ω⟩ : Start q468_network) = z :=
        Option.some.inj hz
      subst z
      exact hle
    · intro hle
      refine ⟨⟨i, k, x.arrival i k ω⟩, rfl, rfl, ?_, hle⟩
      exact add_nonneg ((hp i).2.1 k).1.le ((hp i).2.2.1 k).le
  by_cases hlast : ω ∈ q468_last x i t
  · rw [Set.indicator_of_mem hlast]
    obtain ⟨n, hnt, hlastn⟩ := hlast
    have hnr := (hmem n).mpr hnt
    have hnfinish : ¬ x.arrival i n ω + x.duration i n ω ≤ t := by
      intro hle
      obtain ⟨hlt, j, k, hk⟩ := (hn i n).1
      rcases hlastn j k with ha | ha
      · rw [hk] at ha
        exact (not_le_of_gt hlt) ha
      · rw [hk] at ha
        exact (not_lt_of_ge hle) ha
    have hfilter :
        (Finset.range (x.count i t ω)).filter
          (fun k => completed x (q468_dispatch x) i i k t ω) =
        (Finset.range (x.count i t ω)).erase n := by
      ext k
      rw [Finset.mem_filter, Finset.mem_erase, hfinish k]
      constructor
      · rintro ⟨hk, hle⟩
        refine ⟨?_, hk⟩
        intro he
        subst k
        exact hnfinish hle
      · rintro ⟨hne, hk⟩
        refine ⟨hk, ?_⟩
        have hkt := (hmem k).mp hk
        have hle : x.arrival i k ω ≤ x.arrival i n ω := by
          rcases hlastn i k with h | h
          · exact h
          · exact False.elim ((not_lt_of_ge hkt) h)
        have hne' : x.arrival i k ω ≠ x.arrival i n ω := by
          intro he
          exact hne (hmono.injective he)
        have hlt := lt_of_le_of_ne hle hne'
        exact le_trans ((hn i k).2 ⟨hlt, i, n, rfl⟩) hnt
    unfold count
    rw [hfilter, eq_sub_iff_add_eq]
    have hcard := Finset.card_erase_add_one hnr
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  · rw [Set.indicator_of_not_mem hlast, sub_zero]
    have hfilter :
        (Finset.range (x.count i t ω)).filter
          (fun k => completed x (q468_dispatch x) i i k t ω) =
        Finset.range (x.count i t ω) := by
      ext k
      rw [Finset.mem_filter, hfinish k]
      constructor
      · exact fun h => h.1
      · intro hk
        refine ⟨hk, ?_⟩
        by_contra hnot
        have hgt := lt_of_not_ge hnot
        apply hlast
        refine ⟨k, (hmem k).mp hk, ?_⟩
        intro j m
        by_cases hle : x.arrival j m ω ≤ x.arrival i k ω
        · exact Or.inl hle
        · exact Or.inr (lt_of_lt_of_le hgt
            ((hn i k).2 ⟨lt_of_not_ge hle, j, m, rfl⟩))
    unfold count
    rw [hfilter, Finset.card_range]

def q468_run (x : Process q468_data Ω) (hc : Q468Clock x) : Run x where
  dispatch := q468_dispatch x
  legal := q468_physical x hc
  integrable := by
    intro i j t ht
    by_cases hij : i = j
    · subst j
      letI : IsProbabilityMeasure x.law := x.probability
      have hi : Integrable
          ((q468_last x i t).indicator (fun _ => (1 : ℝ))) x.law :=
        (integrable_const (1 : ℝ)).indicator (q468_last_measurable x i t)
      exact ((hc.arrivalMoment i t ht).1.sub hi).congr
        (q468_diagonal_count x hc i t ht).symm
    · have he :
          (fun ω => (count x (q468_dispatch x) i j t ω : ℝ)) =
            (fun _ : Ω => (0 : ℝ)) := by
        funext ω
        rw [q468_off_count x i j hij t ω, Nat.cast_zero]
      rw [he]
      exact integrable_zero _ _ _

theorem q468_expected
    (x : Process q468_data Ω) (hc : Q468Clock x)
    (i j : LearningQueues.I q468_network) (t : ℝ) (ht : 0 ≤ t) :
    expected (q468_run x hc) i j t =
      if i = j then t - q468_busy_mass t else 0 := by
  classical
  change (∫ ω, (count x (q468_dispatch x) i j t ω : ℝ) ∂x.law) = _
  by_cases hij : i = j
  · subst j
    letI : IsProbabilityMeasure x.law := x.probability
    have hi : Integrable
        ((q468_last x i t).indicator (fun _ => (1 : ℝ))) x.law :=
      (integrable_const (1 : ℝ)).indicator (q468_last_measurable x i t)
    rw [if_pos rfl, integral_congr_ae (q468_diagonal_count x hc i t ht),
      integral_sub (hc.arrivalMoment i t ht).1 hi,
      (hc.arrivalMoment i t ht).2,
      integral_indicator (q468_last_measurable x i t), setIntegral_const]
    change t - (x.law (q468_last x i t)).toReal • (1 : ℝ) =
      t - q468_busy_mass t
    rw [hc.lastMark i t ht, smul_eq_mul, mul_one]
  · simp only [if_neg hij, q468_off_count x i j hij, Nat.cast_zero,
      integral_zero]

theorem q468_busy_limit :
    Tendsto q468_busy_mass atTop (𝓝 ((1 : ℝ) / 2)) := by
  have hneg : Tendsto (fun t : ℝ => -(2 * t)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop (-b / 2)] with t ht
    linarith
  have he : Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have h := (hone.sub he).div_const 2
  rw [sub_zero] at h
  exact h

theorem q468_busy_nonnegative (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ q468_busy_mass t := by
  unfold q468_busy_mass
  have he : Real.exp (-(2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact div_nonneg (sub_nonneg.mpr he) (by norm_num)

theorem q468_stable
    (x : Process q468_data Ω) (hc : Q468Clock x) :
    stable (q468_run x hc) := by
  intro i
  refine ⟨1 / 2, ?_⟩
  apply q468_busy_limit.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hrow :
      (∑ j, expected (q468_run x hc) i j t) =
        t - q468_busy_mass t := by
    simp [q468_expected x hc i _ t ht]
  rw [hrow]
  change q468_busy_mass t = 1 * t - (t - q468_busy_mass t)
  rw [one_mul, sub_sub_cancel]

theorem q468_workload
    (x : Process q468_data Ω) (hc : Q468Clock x) :
    workload (q468_run x hc) := by
  intro j t ht
  have hcol :
      (∑ i, expected (q468_run x hc) i j t) =
        t - q468_busy_mass t := by
    simp [q468_expected x hc _ j t ht]
  rw [hcol]
  change t - q468_busy_mass t ≤ t * (2 - 1 / 2)
  linarith [q468_busy_nonnegative t ht]

theorem q468_line_limits
    (x : Process q468_data Ω) (hc : Q468Clock x) :
    lineLimits (q468_run x hc) q468_diagonal := by
  intro i j
  by_cases hij : i = j
  · subst j
    have hzero :
        Tendsto (fun t : ℝ => q468_busy_mass t / t) atTop (𝓝 0) :=
      q468_busy_limit.div_atTop tendsto_id
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have h := hone.sub hzero
    rw [sub_zero] at h
    simp only [q468_diagonal, if_pos rfl]
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change 1 - q468_busy_mass t / t =
      expected (q468_run x hc) i i t / t
    rw [q468_expected x hc i i t ht.le, if_pos rfl,
      sub_div, div_self ht.ne']
  · simp only [q468_diagonal, if_neg hij]
    have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds
    apply hz.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [q468_expected x hc i j t ht, if_neg hij, zero_div]

theorem q468_payoff_from_lines
    {p : LearningQueues.Parameter} {d : LearningQueues.Input p}
    {x : Process d Ω} (r : Run x) (f : LearningQueues.Flow p)
    (hl : lineLimits r f) :
    longRun r (LearningQueues.rewardRate d f) := by
  unfold longRun cumulative LearningQueues.rewardRate
  simp only [Finset.sum_div, mul_div_assoc]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => d.trueMean i j) atTop
      (𝓝 (d.trueMean i j))).mul (hl i j)

-- 控制器只查看到达记录。负时间戳表示尚未看见该顾客。
def q468_rule (p : WholeReference.Parameter) : WholeReference.Rule p :=
  fun _ h i n =>
    if 0 ≤ h.2.1 i n then some ⟨i, n, h.2.1 i n⟩ else none

theorem q468_rule_measurable (p : WholeReference.Parameter)
    (t : ℝ) (i : WholeReference.Agent p) (n : ℕ)
    (j : WholeReference.Agent p) (k : ℕ) :
    MeasurableSet {h : WholeReference.Seen p |
      ∃ z, q468_rule p t h i n = some z ∧ z.server = j ∧ z.slot = k} := by
  have hm : Measurable (fun h : WholeReference.Seen p => h.2.1 i n) :=
    (measurable_pi_apply n).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have he :
      {h : WholeReference.Seen p |
        ∃ z, q468_rule p t h i n = some z ∧ z.server = j ∧ z.slot = k} =
      {h : WholeReference.Seen p | 0 ≤ h.2.1 i n} ∩
        {_h : WholeReference.Seen p | i = j ∧ n = k} := by
    ext h
    by_cases ha : 0 ≤ h.2.1 i n <;> simp [q468_rule, ha]
  rw [he]
  apply MeasurableSet.inter (measurableSet_le measurable_const hm)
  by_cases h : i = j ∧ n = k
  · have hu :
        {_h : WholeReference.Seen p | i = j ∧ n = k} = Set.univ := by
      ext s
      constructor
      · intro _
        exact Set.mem_univ s
      · intro _
        exact h
    rw [hu]
    exact MeasurableSet.univ
  · have hempty :
        {_h : WholeReference.Seen p | i = j ∧ n = k} = ∅ := by
      ext s
      constructor
      · intro hs
        exact False.elim (h hs)
      · intro hs
        exact False.elim hs
    rw [hempty]
    exact MeasurableSet.empty

theorem q468_adapted
    (e : WholeReference.Environment (q468_parameter Ω) q468_data)
    (hc : Q468Clock e.process) :
    WholeReference.adapted e (q468_run e.process hc)
      (q468_rule (q468_parameter Ω)) := by
  constructor
  · intro t _ i n j k
    exact q468_rule_measurable (q468_parameter Ω) t i n j k
  · filter_upwards [e.process.paths] with ω hp
    intro t _ i n
    change
      (if 0 ≤ (if e.process.arrival i n ω ≤ t then
          e.process.arrival i n ω else -1) then
        some (⟨i, n, if e.process.arrival i n ω ≤ t then
          e.process.arrival i n ω else -1⟩ : Start q468_network)
       else none) =
      (if e.process.arrival i n ω ≤ t then
        some (⟨i, n, e.process.arrival i n ω⟩ : Start q468_network)
       else none)
    by_cases h : e.process.arrival i n ω ≤ t
    · simp [h, ((hp i).2.1 n).1.le]
    · simp [h]

def q468_joint_run
    (e : WholeReference.Environment (q468_parameter Ω) q468_data)
    (hc : Q468Clock e.process) : WholeReference.JointRun e where
  controller := q468_rule (q468_parameter Ω)
  trace := q468_run e.process hc
  limits := some q468_diagonal

def q468_plan (Ω : Type) [MeasurableSpace Ω] :
    WholeReference.Plan (q468_parameter Ω) :=
  ⟨some (q468_rule (q468_parameter Ω)), some q468_diagonal⟩

theorem q468_reachable
    (e : WholeReference.Environment (q468_parameter Ω) q468_data)
    (hc : Q468Clock e.process) :
    PlanGraph.Reachable (WholeReference.model (q468_parameter Ω))
      (q468_input e) (q468_plan Ω) (3 / 8) := by
  let z : WholeReference.Raw (q468_input e) :=
    Sum.inr ⟨e, q468_joint_run e hc⟩
  refine ⟨z, ?_, rfl, ?_⟩
  · change WholeReference.jointOK (q468_input e) e (q468_joint_run e hc)
    refine ⟨rfl, q468_adapted e hc, q468_stable e.process hc,
      q468_workload e.process hc, ?_⟩
    exact ⟨q468_line_limits e.process hc,
      q468_payoff_from_lines (q468_run e.process hc) q468_diagonal
        (q468_line_limits e.process hc)⟩
  · exact q468_diagonal_value

theorem q468_all_lifts_excluded
    (e : WholeReference.Environment (q468_parameter Ω) q468_data)
    (m : ModelJudge.Model (WholeReference.Input (q468_parameter Ω))
      (WholeReference.Plan (q468_parameter Ω))
      (WholeReference.Value (q468_parameter Ω)))
    (hm : q468_preserves_fragment m) :
    ∀ v : ℝ, ¬ PlanGraph.Reachable m (q468_input e) (q468_plan Ω) v := by
  intro v hr
  obtain ⟨z, hz, hp, _⟩ := hr
  have hfrag := hm (q468_input e) z rfl hz
  rw [hp] at hfrag
  exact q468_exclusion (d := q468_input e) (a := q468_plan Ω)
    (f := q468_diagonal) (y := q468_opposite)
    rfl q468_opposite_valid q468_gap hfrag

theorem verified :
    (∀ (p : WholeReference.Parameter)
      (d : WholeReference.Input p) (a : WholeReference.Plan p) (v : ℝ),
      d.horizon = none →
      PlanGraph.Reachable (WholeReference.model p) d a v →
      ∃ f : LearningQueues.Flow p.network,
        a.limits = some f ∧
        LearningQueues.validFlow d.original d.original.epsilon f ∧
        v = LearningQueues.rewardRate d.original f ∧
        (d.joint = none →
          ∀ y, LearningQueues.validFlow d.original d.original.epsilon y →
            LearningQueues.rewardRate d.original y ≤
              LearningQueues.rewardRate d.original f)) ∧
    (LearningQueues.validFlow q468_data q468_data.epsilon q468_opposite ∧
      LearningQueues.rewardRate q468_data q468_diagonal = 3 / 8 ∧
      LearningQueues.rewardRate q468_data q468_opposite = 10 / 8) ∧
    (∀ (S : Type) [MeasurableSpace S]
      (e : WholeReference.Environment (q468_parameter S) q468_data),
      WholeReference.validNoise e →
      Q468Clock e.process →
      (WholeReference.model (q468_parameter S)).accepts (q468_input e) ∧
      PlanGraph.Reachable (WholeReference.model (q468_parameter S))
        (q468_input e) (q468_plan S) (3 / 8) ∧
      ∀ m : ModelJudge.Model (WholeReference.Input (q468_parameter S))
          (WholeReference.Plan (q468_parameter S))
          (WholeReference.Value (q468_parameter S)),
        q468_preserves_fragment m →
        (∀ v : ℝ,
          ¬ PlanGraph.Reachable m (q468_input e) (q468_plan S) v) ∧
        ¬ PlanGraph.Equivalent (WholeReference.model (q468_parameter S)) m) := by
  refine ⟨?_, ⟨q468_opposite_valid, q468_diagonal_value,
    q468_opposite_value⟩, ?_⟩
  · intro p d a v ht hr
    exact q468_reference_projection d a v ht hr
  · intro S inst e hn hc
    have ha := q468_accepted e hn
    have hr := q468_reachable e hc
    refine ⟨ha, hr, ?_⟩
    intro m hm
    have hex := q468_all_lifts_excluded e m hm
    refine ⟨hex, ?_⟩
    intro heq
    exact hex (3 / 8)
      ((heq.2 (q468_input e) ha (q468_plan S) (3 / 8)).mp hr)

end
#check _root_.verified
#print axioms verified
