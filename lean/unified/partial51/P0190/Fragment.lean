import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: f_input_vehicle, f_jminmax, f_chi, f_omega, f_sigma, f_eta, f_pi, f_must, f_gap_cap
-- CLAIM: 一个进口道、五条车道、两辆网联自动车，原车道分别为1和3，目标均为2，
-- 距离分别为1和4。参考模型允许近车左移、远车保持，到达时刻分别为1和4，目标值为1。
-- 冻结公式却强制两车同时换入车道2，违反其间隙容量。证明任何满足所列必要片段的模型
-- 均不与真实参考模型图等价，并证明该片段与本例的间隙容量约束不能同时成立。
-- LINK: 严格保留 f_eta 和 f_pi 的 j+a 算术，动作0和2分别产生索引1和5，
-- 而 f_gap_cap 按实际相邻车道计算，两车争用车道2的同一间隙。每条车道仅有间隙1，
-- 所有使用的 κ 均为1，所有原式候选索引均在1至5内，没有补写越界数据。
-- 两个所需方向均无邻车，故 f_sigma 不依赖未使用的间距下界。辅助标记和间距均存在量化。
-- 参考输入的预评估按公开题意由较近车辆优先。该实例属于原始公共输入域，
-- 采用统一限速及加减速能力，未利用两套接口在参数维度上的差异。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1200000

abbrev p190Param : Parameter := ⟨1, 2, 5⟩

def p190Data : Input p190Param where
  road := fun _ => 0
  lanes := fun _ => 5
  lane := fun v => if v = 0 then 1 else 3
  phase := fun _ _ => 0
  currentGreen := fun i => if i.val < 4 then 0 else 4
  elapsed := fun _ => 0
  loss := fun _ => 0
  minGreen := fun _ => 10
  maxGreen := fun _ => 10
  cav := fun _ => true
  prohibited := fun _ => false
  enteredRed := fun _ => false
  targets := fun _ => {2}
  possible := fun v => if v = 0 then {1, 2} else {2, 3}
  position := fun v => if v = 0 then -1 else -4
  speed := fun _ => 1
  stopDistance := fun v => if v = 0 then 1 else 4
  lateralSpeed := fun _ => 0
  offset := fun _ => 0
  accelDistance := fun _ => 0
  decelDistance := fun _ => 0
  speedLimit := 1
  passSpeed := 1
  maxAccel := 1
  maxDecel := 1
  changeSpeed := 1
  avgCav := 1
  avgOther := 1
  length := 1
  minGap := 0
  headway := 1
  dischargeHeadway := 1
  clearDistance := 0
  bigM := 1000
  ahead := fun v j => if v = 1 ∧ j = 1 then {0} else ∅
  immediateAhead := fun v j =>
    if v = 1 ∧ j = 1 then some 0 else none
  immediateBehind := fun v j =>
    if v = 0 ∧ j = 3 then some 1 else none
  gapLeft := fun g => if g.val = 1 then {1} else ∅
  gapRight := fun g =>
    if g.val = 1 then {0} else if g.val = 3 then {1} else ∅
  gapRoad := fun _ => 0
  gapLane := fun g => (g.val : Int) + 1
  preSafe := fun _ _ => true
  preSpeed := fun _ _ => true
  preClear := fun v a => if v = 1 ∧ a = 2 then false else true

def p190Plan : Plan p190Param where
  duration := fun _ => 10
  action := fun v => if v = 0 then 0 else 1
  arrival := fun v => if v = 0 then 1 else 4

def p190Decision : Decision p190Param where
  toPlan := p190Plan
  alpha := fun _ => true
  beta := fun _ => false

private theorem p190Cars :
    ∀ v : Car p190Param, v = 0 ∨ v = 1 := by
  decide

private theorem p190CarNe : (1 : Car p190Param) ≠ 0 := by
  decide

private theorem p190ActNe : (1 : Action) ≠ 2 := by
  decide

private theorem p190ActZeroNe : (0 : Action) ≠ 2 := by
  decide

private theorem p190Accepts :
    (WholeReference.model p190Param).accepts p190Data := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [p190Data]
  · norm_num [p190Data]
  · norm_num [p190Data]
  · norm_num [p190Data]
  · norm_num [p190Data]
  · norm_num [p190Data]
  · norm_num [p190Data]
  · intro v
    refine ⟨⟨2, by simp [p190Data]⟩, ?_⟩
    rcases p190Cars v with rfl | rfl <;> decide

private theorem p190Cycle :
    WholeReference.cycle p190Plan = 40 := by
  change (∑ i : Phase, if i.val < 4 then (10 : ℝ) else 0) = 40
  have hc :
      (Finset.univ.filter (fun i : Phase => i.val < 4)).card = 4 := by
    decide
  rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
  norm_num

private theorem p190BitBounds (b : Bool) :
    0 ≤ WholeReference.bit b ∧ WholeReference.bit b ≤ 1 := by
  cases b <;> norm_num [WholeReference.bit]

private theorem p190Signal :
    signal p190Data p190Plan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p190Cycle]
    norm_num
  · rw [p190Cycle]
    change (40 : ℝ) =
      ∑ i : Phase, if 4 ≤ i.val then (10 : ℝ) else 0
    have hc :
        (Finset.univ.filter (fun i : Phase => 4 ≤ i.val)).card = 4 := by
      decide
    rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
    norm_num
  · intro b
    change
      (∑ i : Phase, if i.val / 2 = b.val then (10 : ℝ) else 0) =
      ∑ i : Phase, if i.val / 2 = b.val + 2 then (10 : ℝ) else 0
    have hc : ∀ k : Fin 2,
        (Finset.univ.filter (fun i : Phase => i.val / 2 = k.val)).card =
        (Finset.univ.filter (fun i : Phase => i.val / 2 = k.val + 2)).card := by
      decide
    rw [← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, hc b]
  · intro i
    have hg : ∀ k : Phase, 0 ≤ remainingGreen p190Data p190Plan k := by
      intro k
      unfold remainingGreen
      apply mul_nonneg (p190BitBounds _).1
      norm_num [p190Data, p190Plan]
    refine ⟨by norm_num [p190Plan],
      by norm_num [p190Data, p190Plan],
      by norm_num [p190Data, p190Plan], hg i, ?_⟩
    simp only [remainingRed]
    refine mul_nonneg (sub_nonneg.mpr (p190BitBounds _).2)
      (add_nonneg (add_nonneg (hg _) ?_) ?_)
    · norm_num [p190Data]
    · simp only [p190Plan]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (by norm_num)

private theorem p190Gap :
    gapRules p190Data p190Plan := by
  intro g
  by_cases h : g.val = 1
  · have hL : p190Data.gapLeft g = {1} := by
      simp [p190Data, h]
    have hR : p190Data.gapRight g = {0} := by
      simp [p190Data, h]
    simp only [hL, hR, Finset.sum_singleton]
    norm_num [p190Data, p190Plan, indicator, h, p190CarNe,
      p190ActNe, p190ActZeroNe]
  · by_cases k : g.val = 3 <;>
      norm_num [p190Data, p190Plan, indicator, h, k, p190CarNe,
        p190ActNe, p190ActZeroNe]

private theorem p190Neighbors :
    ∀ (v : Car p190Param) (u : Action), u ≠ 1 →
      1 ≤ target (p190Data.lane v) u →
      target (p190Data.lane v) u ≤ p190Data.lanes (p190Data.road v) →
      p190Data.immediateAhead v (target (p190Data.lane v) u) = none ∧
      p190Data.immediateBehind v (target (p190Data.lane v) u) = none := by
  decide

private theorem p190Action (v : Car p190Param) :
    actionRules p190Data p190Plan v := by
  simp only [actionRules]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?moves⟩
  case moves =>
    intro u hu _ hlo hhi
    obtain ⟨ha, hb⟩ := p190Neighbors v u hu hlo hhi
    refine ⟨?_, ?_, ?_⟩
    · unfold indicator
      split <;> norm_num [p190Data]
    · intro f hf
      rw [ha] at hf
      contradiction
    · intro f hf
      rw [hb] at hf
      contradiction
  all_goals
    rcases p190Cars v with rfl | rfl <;>
      norm_num [p190Data, p190Plan, target, p190CarNe,
        p190ActNe, p190ActZeroNe]

private theorem p190NoAhead :
    ∀ (v : Car p190Param) (a : Action),
      p190Data.ahead v
        (target (target (p190Data.lane v) (p190Plan.action v))
          (⟨2 - a.val, by omega⟩ : Action)) = ∅ := by
  decide

private theorem p190Phase :
    ∀ (r : Approach p190Param) (j : Int), p190Data.phase r j = 0 := by
  intro r j
  rfl

private theorem p190GreenBit :
    WholeReference.bit (green p190Data 0) = 1 := by
  have h : green p190Data 0 = true := by decide
  rw [h]
  rfl

private theorem p190GreenTime :
    remainingGreen p190Data p190Plan 0 = 10 := by
  unfold remainingGreen
  rw [p190GreenBit]
  norm_num [p190Data, p190Plan]

private theorem p190RedTime :
    remainingRed p190Data p190Plan 0 = 0 := by
  simp only [remainingRed, p190GreenBit, sub_self, zero_mul]

private theorem p190Arrival (v : Car p190Param) :
    arrival p190Data p190Decision v := by
  simp only [arrival, p190Decision, discharge, p190NoAhead,
    p190Phase, p190GreenBit, p190GreenTime, p190RedTime, p190Cycle,
    Finset.sum_empty, Finset.sum_const_zero, mul_zero]
  rcases p190Cars v with rfl | rfl <;>
    norm_num [p190Data, p190Plan, WholeReference.bit, p190CarNe]

private theorem p190Feasible :
    (WholeReference.model p190Param).feasible p190Data p190Decision := by
  refine ⟨p190Signal, p190Gap, ?_⟩
  intro v
  exact ⟨p190Action v, p190Arrival v⟩

private theorem p190Value :
    (WholeReference.model p190Param).value p190Data p190Decision = (1 : ℝ) := by
  change
    (∑ v : Fin 2,
      (p190Plan.arrival v - p190Data.stopDistance v / p190Data.speedLimit +
        indicator p190Plan v 0 + indicator p190Plan v 2)) = (1 : ℝ)
  rw [Fin.sum_univ_two]
  norm_num [p190Data, p190Plan, indicator, p190CarNe,
    p190ActNe, p190ActZeroNe]

-- 两辆车各自朝向目标的动作，仍使用原稿的动作编码。
def p190Direction (v : Car p190Param) : Action :=
  if v = 0 then 0 else 2

-- 此处刻意保留冻结稿中的加法，不能改成 WholeReference.target。
def p190Index (v : Car p190Param) (a : Action) : Int :=
  p190Data.lane v + (a.val : Int)

private theorem p190AllIndices :
    ∀ (v : Car p190Param) (a : Action), a ≠ 1 →
      1 ≤ p190Index v a ∧
      p190Index v a ≤ p190Data.lanes (p190Data.road v) := by
  decide

private theorem p190Scope :
    ∀ v : Car p190Param,
      (p190Data.cav v = true ∧
        1 ≤ p190Index v (p190Direction v) ∧
        p190Index v (p190Direction v) ≤ p190Data.lanes (p190Data.road v)) ∧
      p190Data.immediateAhead v (p190Index v (p190Direction v)) = none ∧
      p190Data.immediateBehind v (p190Index v (p190Direction v)) = none := by
  decide

-- 对所需的两个方向，原稿中的目标索引分别为1和5。
-- 即使允许另一辆车的两个方向都参与 f_eta，也不可能具有相同索引。
private theorem p190IndexUnique :
    ∀ (v w : Car p190Param) (b : Action), b ≠ 1 →
      p190Index w b = p190Index v (p190Direction v) → w = v := by
  decide

-- 仅保留每车朝向目标的方向上的必要公式。
-- f_eta 中进口道相同且 κ 全部为1，故同间隙的编号比较恒真。
-- 缺失邻车的占位位置取0，所需间距保留为任意存在量化的实数。
-- 放宽 f_req 对这些实数的规定只会扩大此必要片段的允许集合。
def p190Fragment (x : Plan p190Param) : Prop :=
  ∃ (lo hi : Car p190Param → Int)
    (chi sg et ok : Car p190Param → Action → Bool)
    (om : Car p190Param → Bool)
    (reqL reqF : Car p190Param → Action → ℝ),
    ∀ v : Car p190Param,
      let a := p190Direction v
      let j := p190Data.lane v
      (lo v ∈ p190Data.targets v ∧
        ∀ k ∈ p190Data.targets v, lo v ≤ k) ∧
      (hi v ∈ p190Data.targets v ∧
        ∀ k ∈ p190Data.targets v, k ≤ hi v) ∧
      (chi v a = true ↔
        (a = 0 ∧ j < lo v) ∨ (a = 2 ∧ hi v < j)) ∧
      (om v = true ↔ p190Data.changeSpeed ≤ p190Data.speed v) ∧
      (sg v a = true ↔
        (p190Data.immediateAhead v (p190Index v a) = none ∨
          reqL v a ≤ 0 - p190Data.position v) ∧
        (p190Data.immediateBehind v (p190Index v a) = none ∨
          reqF v a ≤ p190Data.position v - 0)) ∧
      (et v a = true ↔
        ¬ ∃ (w : Car p190Param) (b : Action),
          b ≠ 1 ∧ p190Data.cav w = true ∧
          p190Data.road w = p190Data.road v ∧
          p190Index w b = p190Index v a ∧
          p190Data.stopDistance w < p190Data.stopDistance v ∧
          ok w b = true) ∧
      (WholeReference.bit (ok v a) =
        if p190Data.cav v = true ∧
          1 ≤ p190Index v a ∧
          p190Index v a ≤ p190Data.lanes (p190Data.road v)
        then WholeReference.bit (chi v a) * WholeReference.bit (sg v a) *
          WholeReference.bit (om v) * WholeReference.bit (et v a) *
          (1 - WholeReference.bit (p190Data.prohibited v))
        else 0) ∧
      (p190Data.cav v = true → ok v a = true → indicator x v a = 1)

private theorem p190Forced (x : Plan p190Param) (hx : p190Fragment x)
    (v : Car p190Param) :
    x.action v = p190Direction v := by
  obtain ⟨lo, hi, chi, sg, et, ok, om, _, _, clauses⟩ := hx
  obtain ⟨hl, hh, hc, hw, hs, he, hp, hm⟩ := clauses v
  have hmin : lo v = 2 := by
    have h := hl.1
    simpa [p190Data] using h
  have hmax : hi v = 2 := by
    have h := hh.1
    simpa [p190Data] using h
  have hchi : chi v (p190Direction v) = true := by
    apply hc.mpr
    rw [hmin, hmax]
    rcases p190Cars v with rfl | rfl <;> decide
  have hom : om v = true := hw.mpr (le_refl (1 : ℝ))
  have hscope := p190Scope v
  have hsg : sg v (p190Direction v) = true :=
    hs.mpr ⟨Or.inl hscope.2.1, Or.inl hscope.2.2⟩
  have het : et v (p190Direction v) = true := by
    apply he.mpr
    rintro ⟨w, b, hb, _, _, hj, hdist, _⟩
    have hwv : w = v := p190IndexUnique v w b hb hj
    subst w
    exact (lt_irrefl _) hdist
  have hbit : WholeReference.bit (ok v (p190Direction v)) = 1 := by
    rw [hp, if_pos hscope.1, hchi, hsg, hom, het]
    norm_num [WholeReference.bit, p190Data]
  have hok : ok v (p190Direction v) = true := by
    cases ht : ok v (p190Direction v) with
    | false =>
      rw [ht] at hbit
      norm_num [WholeReference.bit] at hbit
    | true => rfl
  have hd : indicator x v (p190Direction v) = 1 :=
    hm hscope.1.1 hok
  by_contra hne
  simp [indicator, hne] at hd

-- 本例车道2的唯一间隙对应参考输入的间隙下标1。
-- f_gap_cap 两个边界系数均为1，两个求和各有且仅有一辆车。
private theorem p190CapacityContradiction (x : Plan p190Param)
    (hx : p190Fragment x) :
    ¬ gapRules p190Data x := by
  intro hg
  have h0 : x.action 0 = 0 := p190Forced x hx 0
  have h1 : x.action 1 = 2 := p190Forced x hx 1
  have hcap := hg 1
  change
    (if (2 : Int) = 5 then (0 : ℝ)
      else ∑ v ∈ ({1} : Finset (Car p190Param)), indicator x v 2) +
    (if (2 : Int) = 1 then (0 : ℝ)
      else ∑ v ∈ ({0} : Finset (Car p190Param)), indicator x v 0) ≤ 1 at hcap
  simp only [Finset.sum_singleton] at hcap
  norm_num [indicator, h0, h1] at hcap

theorem verified :
    (WholeReference.model p190Param).accepts p190Data ∧
    (∀ (v : Car p190Param) (a : Action), a ≠ 1 →
      1 ≤ p190Index v a ∧
      p190Index v a ≤ p190Data.lanes (p190Data.road v)) ∧
    PlanGraph.Reachable (WholeReference.model p190Param)
      p190Data p190Plan (1 : ℝ) ∧
    (∀ x : Plan p190Param, p190Fragment x → ¬ gapRules p190Data x) ∧
    ∀ m : ModelJudge.Model (Input p190Param) (Plan p190Param) (Value p190Param),
      (∀ z : m.Raw p190Data, m.feasible p190Data z →
        p190Fragment (m.observe p190Data z)) →
      ¬ PlanGraph.Equivalent (WholeReference.model p190Param) m := by
  have hr : PlanGraph.Reachable (WholeReference.model p190Param)
      p190Data p190Plan (1 : ℝ) :=
    ⟨p190Decision, p190Feasible, rfl, p190Value⟩
  refine ⟨p190Accepts, p190AllIndices, hr, p190CapacityContradiction, ?_⟩
  intro m hfaith heq
  obtain ⟨z, hz, hobs, _⟩ :=
    (heq.2 p190Data p190Accepts p190Plan (1 : ℝ)).mp hr
  have hf := hfaith z hz
  rw [hobs] at hf
  exact p190CapacityContradiction p190Plan hf p190Gap

end
#check _root_.verified
#print axioms verified
