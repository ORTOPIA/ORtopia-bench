import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: graph
-- IDS: dataDomains, timeDomains, speedDomains, departureDefinition, pathTiming,
-- boundarySpeeds, stageOrder, speedRelations, distanceBalance, lambdaReverse,
-- nonmovingHeadway, originOrder, successorDomain, degreeChain, minHeadway,
-- maxHeadway, BDefinition, BRule, speedRecords, UDefinition, checkTimes,
-- alphaBetaDefinition, zetaDefinition, safetyChecks, totalArrival
-- CLAIM: 两列直通车同起点共用一个移动闭塞区段，运行时间为2，长度为1，
-- 限速和三种加制动能力均为1，安全附加时间为2，最短最长间隔均为1，
-- H=3，M=10，双向均检查。原稿允许0、1秒出发，2、3秒到达，
-- 发车顺序和直接后继为0到1，区段顺序为1到0，目标值为5。
-- 证明该输入被双方接受，原稿完整可行，而参考模型不存在任何可行计划。
-- LINK: 原稿 originOrder 只约束 mu 的互补性及 x≤mu，lambdaReverse
-- 只约束区段顺序的互补性。原稿没有同起点同首段时 mu=lambda 的等式。
-- 保留这一遗漏，不把参考 ordering 中的等式补入原稿。反向区段记录
-- 使两个检查的 zeta 均为零，六项有限放宽全部逐项验证。
-- 本参数下每车只有一个区段，起终边界直接对应 u,w，后继区段约束为空。
-- 所有派生量按原式代入，未定义的顺序记录以零延拓。逐段及逐对数据
-- 采用公开标量的统一特例，见证属于原稿公开数据域，无需利用额外输入字段。
-- 另证明任何在此输入上保留该原稿全部可行提升的模型均不可能等价。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1600000

abbrev rail154P : Parameter :=
  ⟨2, 1, fun _ => 0⟩

def rail154D : Input rail154P where
  path := fun _ _ => 0
  duration := fun _ _ => 2
  moving := fun _ => true
  through := fun _ => true
  length := fun _ => 1
  speedLimit := fun _ _ => 1
  accelerationMax := fun _ _ => 1
  brakeMax := fun _ _ => 1
  emergencyBrake := fun _ _ => 1
  safety := 2
  minHeadway := 1
  maxHeadway := 1
  bigM := 10
  horizon := 3
  origin := fun _ => 0
  adjacent := fun _ _ => false
  checkPair := fun i j _ _ _ => decide (i ≠ j)

structure Rail154Vars where
  t : Train rail154P → ℕ
  b : Train rail154P → ℕ
  c : Train rail154P → ℕ
  u : Train rail154P → ℝ
  v : Train rail154P → ℝ
  w : Train rail154P → ℝ
  a : Train rail154P → ℝ
  d : Train rail154P → ℝ
  lam : Train rail154P → Train rail154P → Bool
  mu : Train rail154P → Train rail154P → Bool
  x : Train rail154P → Train rail154P → Bool

def rail154Lift : Rail154Vars where
  t := fun k => k.val
  b := fun k => k.val + 1
  c := fun k => k.val + 1
  u := fun _ => 0
  v := fun _ => 1
  w := fun _ => 0
  a := fun _ => 1
  d := fun _ => -1
  lam := fun i j => decide (j.val < i.val)
  mu := fun i j => decide (i.val < j.val)
  x := fun i j => decide (i.val < j.val)

def rail154View (d : Input rail154P) (r : Rail154Vars) :
    Plan rail154P where
  enter := fun k e =>
    if e.val = 0 then r.t k else r.t k + d.duration k 0
  speed := fun k e =>
    if e.val = 0 then r.u k else r.w k
  cruiseStart := fun k _ => r.b k
  cruiseEnd := fun k _ => r.c k
  cruiseSpeed := fun k _ => r.v k
  acceleration := fun k _ => r.a k
  braking := fun k _ => r.d k
  leads := fun i j _ => r.lam i j
  first := r.mu
  next := r.x

def rail154Domain (d : Input rail154P) : Prop :=
  0 < d.horizon ∧
  (∃ m : ℕ, 0 < m ∧ d.bigM = (m : ℝ)) ∧
  0 ≤ d.safety ∧
  0 < d.length 0 ∧
  (∀ k, d.duration k 0 ≤ d.horizon ∧
    0 < d.speedLimit k 0 ∧
    0 < d.accelerationMax k 0 ∧
    0 < d.brakeMax k 0 ∧
    0 < d.emergencyBrake k 0 ∧
    (d.duration k 0 : ℝ) + d.safety ≤ d.bigM) ∧
  (∀ i j, i ≠ j → d.origin i = d.origin j →
    0 ≤ d.minHeadway ∧ d.minHeadway ≤ d.maxHeadway) ∧
  (∀ i j, d.checkPair i j 0 0 0 = true →
    i ≠ j ∧ d.moving 0 = true)

-- 单区段情形的 h=t，离开时刻=t+r，所有时刻变量使用自然数。
def rail154Run (d : Input rail154P) (r : Rail154Vars)
    (k : Train rail154P) : Prop :=
  let t := r.t k
  let b := r.b k
  let c := r.c k
  let f := t + d.duration k 0
  let da := (b : ℝ) - (t : ℝ)
  let dc := (c : ℝ) - (b : ℝ)
  let db := (f : ℝ) - (c : ℝ)
  t ≤ d.horizon ∧ b ≤ d.horizon ∧ c ≤ d.horizon ∧
  f ≤ d.horizon ∧
  0 ≤ r.u k ∧ 0 ≤ r.v k ∧ 0 ≤ r.w k ∧
  r.u k ≤ d.speedLimit k 0 ∧ r.v k ≤ d.speedLimit k 0 ∧
  0 ≤ r.a k ∧ r.a k ≤ d.accelerationMax k 0 ∧
  -d.brakeMax k 0 ≤ r.d k ∧ r.d k ≤ 0 ∧
  r.u k = 0 ∧ r.w k = 0 ∧
  t ≤ b ∧ b ≤ c ∧ c ≤ f ∧
  r.v k = r.u k + r.a k * da ∧
  r.w k = r.v k + r.d k * db ∧
  d.length 0 = (r.u k + r.v k) / 2 * da +
    r.v k * dc + (r.v k + r.w k) / 2 * db

-- lam 与 mu 分别代入各自出现的原稿公式。
def rail154Orders (d : Input rail154P) (r : Rail154Vars)
    (i j : Train rail154P) : Prop :=
  let l := bit (r.lam i j)
  let m := bit (r.mu i j)
  let hij := bit (r.x i j)
  let hji := bit (r.x j i)
  let ti := (r.t i : ℝ)
  let tj := (r.t j : ℝ)
  (i = j → r.lam i j = false) ∧
  (i.val < j.val →
    bit (r.lam j i) = 1 - l ∧
    (d.moving 0 = false →
      tj + (d.duration j 0 : ℝ) + d.safety - d.bigM * l ≤ ti ∧
      ti + (d.duration i 0 : ℝ) + d.safety -
        d.bigM * (1 - l) ≤ tj)) ∧
  (¬ (i ≠ j ∧ d.origin i = d.origin j) →
    r.mu i j = false ∧ r.x i j = false) ∧
  (i ≠ j → d.origin i = d.origin j →
    bit (r.mu j i) = 1 - m ∧ hij ≤ m ∧
    tj + d.minHeadway - d.bigM * m ≤ ti ∧
    ti + d.minHeadway - d.bigM * (1 - m) ≤ tj ∧
    ti - tj ≤ d.maxHeadway + d.bigM * m + d.bigM * (1 - hji) ∧
    tj - ti ≤ d.maxHeadway + d.bigM * (1 - m) +
      d.bigM * (1 - hij))

-- B 由零一项的有限和唯一确定，直接代入 BRule。
def rail154Chain (d : Input rail154P) (r : Rail154Vars)
    (i : Train rail154P) : Prop :=
  let outDegree := ∑ j : Fin 2, bit (r.x i j)
  let inDegree := ∑ j : Fin 2, bit (r.x j i)
  let count :=
    (∑ j : Fin 2, bit (d.through j) * bit (r.x i j)) +
    ∑ j : Fin 2, ∑ h : Fin 2,
      if j ≠ i ∧ h ≠ i ∧ h ≠ j then
        bit (d.through h) * bit (r.x i j) * bit (r.x j h)
      else 0
  outDegree ≤ 1 ∧ inDegree ≤ 1 ∧
  (∑ k : Fin 2, ∑ j : Fin 2,
    if d.origin k = d.origin i ∧ d.origin j = d.origin i
    then bit (r.x k j) else 0) =
    (∑ k : Fin 2,
      if d.origin k = d.origin i then (1 : ℝ) else 0) - 1 ∧
  (d.through i = false → count = outDegree) ∧
  (d.through i = true → count ≤ 1)

-- 显式计算 A,E,D、两个时间标记、重叠标记、六项速度标记及最大速度。
-- 零标记的反向一秒限制使用整数减法，距离比较使用实数减法。
def rail154Safety (d : Input rail154P) (r : Rail154Vars)
    (i j : Train rail154P) : Prop :=
  let ta := r.t i + d.duration i 0
  let te := r.t j
  let td := r.t j + d.duration j 0
  let al : ℝ := if te ≤ ta then 1 else 0
  let be : ℝ := if ta ≤ td then 1 else 0
  let ze := al * be * bit (r.lam i j)
  let u := r.u j
  let v := r.v j
  let w := r.w j
  let top := max u (max v w)
  let f1 := bit (decide (u ≤ v))
  let f2 := bit (decide (u = v))
  let f3 := bit (decide (v ≤ u))
  let f4 := bit (decide (v ≤ w))
  let f5 := bit (decide (v = w))
  let f6 := bit (decide (w ≤ v))
  let test := fun (a b : ℝ) =>
    top / d.emergencyBrake j 0 + d.safety -
      d.bigM * (3 - a - b - ze) ≤ (td : ℝ) - (ta : ℝ)
  (al = 0 → (ta : ℤ) ≤ (te : ℤ) - 1) ∧
  (be = 0 → (td : ℤ) + 1 ≤ (ta : ℤ)) ∧
  test f1 f4 ∧ test f3 f6 ∧ test f2 f5 ∧
  test f1 f5 ∧ test f2 f6 ∧ test f1 f6

def rail154Feasible (d : Input rail154P) (r : Rail154Vars) : Prop :=
  (∀ k, rail154Run d r k) ∧
  (∀ i j, rail154Orders d r i j) ∧
  (∀ i, rail154Chain d r i) ∧
  (∀ i j, d.checkPair i j 0 0 0 = true → rail154Safety d r i j)

def rail154Arrival (d : Input rail154P) (r : Rail154Vars) : ℝ :=
  ∑ k : Fin 2, ((r.t k + d.duration k 0 : ℕ) : ℝ)

def rail154Original :
    ModelJudge.Model (Input rail154P) (Plan rail154P) (Value rail154P) where
  Raw := fun _ => Rail154Vars
  accepts := rail154Domain
  feasible := rail154Feasible
  observe := rail154View
  value := rail154Arrival
  sense := .min

theorem rail154Cases (k : Train rail154P) : k = 0 ∨ k = 1 := by
  have hk : k.val < 2 := k.isLt
  have h : k.val = 0 ∨ k.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem rail154Ne : (0 : Train rail154P) ≠ 1 := by
  decide

theorem rail154Lt : (0 : Train rail154P) < 1 := by
  decide

theorem rail154ValZero : (0 : Train rail154P).val = 0 := rfl

theorem rail154ValOne : (1 : Train rail154P).val = 1 := rfl

theorem rail154OriginalAccepts : rail154Original.accepts rail154D := by
  change rail154Domain rail154D
  refine ⟨by norm_num [rail154D],
    ⟨10, by norm_num, by norm_num [rail154D]⟩,
    by norm_num [rail154D], by norm_num [rail154D], ?_, ?_, ?_⟩
  · intro k
    norm_num [rail154D]
  · intro i j _ _
    norm_num [rail154D]
  · intro i j h
    exact ⟨by simpa [rail154D] using h, rfl⟩

theorem rail154ReferenceAccepts :
    (WholeReference.model rail154P).accepts rail154D := by
  refine ⟨by norm_num [rail154D], by norm_num [rail154D],
    by norm_num [rail154D], by norm_num [rail154D], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · intro a b _
      apply Fin.ext
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      omega
    · change (∑ _e : Fin 1, (2 : ℕ)) ≤ 3
      norm_num [Fin.sum_univ_succ]
  · intro k e
    norm_num [rail154D]
  · intro s
    norm_num [rail154D]
  · intro r s h
    simp [rail154D] at h
  · intro i j a b s h
    have hn : i ≠ j := by simpa [rail154D] using h
    refine ⟨hn, ⟨a, ?_⟩, ⟨b, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact Subsingleton.elim (rail154D.path i a : Fin 1) (s : Fin 1)
    · exact Subsingleton.elim (rail154D.path j b : Fin 1) (s : Fin 1)

theorem rail154RunOK (k : Train rail154P) :
    rail154Run rail154D rail154Lift k := by
  rcases rail154Cases k with rfl | rfl <;>
    norm_num [rail154Run, rail154D, rail154Lift,
      rail154ValZero, rail154ValOne]

theorem rail154OrdersOK (i j : Train rail154P) :
    rail154Orders rail154D rail154Lift i j := by
  rcases rail154Cases i with rfl | rfl <;>
    rcases rail154Cases j with rfl | rfl <;>
    simp only [rail154Orders, rail154D, rail154Lift,
      rail154ValZero, rail154ValOne] <;>
    norm_num [bit, rail154Ne, rail154Ne.symm, rail154Lt]

theorem rail154ChainOK (i : Train rail154P) :
    rail154Chain rail154D rail154Lift i := by
  rcases rail154Cases i with rfl | rfl <;>
    simp only [rail154Chain, Fin.sum_univ_two] <;>
    simp only [rail154D, rail154Lift,
      rail154ValZero, rail154ValOne] <;>
    norm_num [bit, rail154Ne, rail154Ne.symm, rail154Lt]

theorem rail154SafetyOK (i j : Train rail154P) :
    rail154D.checkPair i j 0 0 0 = true →
      rail154Safety rail154D rail154Lift i j := by
  rcases rail154Cases i with rfl | rfl <;>
    rcases rail154Cases j with rfl | rfl <;>
    norm_num [rail154Safety, rail154D, rail154Lift, bit, max_def,
      rail154Ne, rail154Ne.symm, rail154ValZero, rail154ValOne]

theorem rail154LiftFeasible :
    rail154Original.feasible rail154D rail154Lift := by
  exact ⟨rail154RunOK, rail154OrdersOK, rail154ChainOK, rail154SafetyOK⟩

theorem rail154LiftValue :
    rail154Original.value rail154D rail154Lift = 5 := by
  change rail154Arrival rail154D rail154Lift = 5
  norm_num [rail154Arrival, rail154D, rail154Lift,
    Fin.sum_univ_two, rail154ValZero, rail154ValOne]

-- 见证的 x 还满足题面关于实际直接后继的双向定义。
theorem rail154ActualNext (i j : Train rail154P) :
    rail154Lift.x i j = true ↔
      rail154Lift.t i < rail154Lift.t j ∧
      ¬ ∃ k : Train rail154P,
        rail154D.origin k = rail154D.origin i ∧
        rail154Lift.t i < rail154Lift.t k ∧
        rail154Lift.t k < rail154Lift.t j := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [rail154Lift] using h
    · rintro ⟨k, _, ha, hb⟩
      change i.val < k.val at ha
      change k.val < j.val at hb
      have hj : j.val < 2 := j.isLt
      omega
  · intro h
    simpa [rail154Lift] using h.1

theorem rail154OriginalReachable :
    PlanGraph.Reachable rail154Original rail154D
      (rail154View rail154D rail154Lift) 5 := by
  exact ⟨rail154Lift, rail154LiftFeasible, rfl, rail154LiftValue⟩

-- 参考模型中一旦 i 先于 j 发车，同首段条件便强制对应的区段记录为真。
-- 有限时间范围和最短间隔随后强制进入时刻为0、1，离开时刻为2、3。
-- 第(1,6)项必激活，即使只使用巡航速度非负，也已推出矛盾。
theorem rail154ReferenceImpossible (y : Plan rail154P)
    (hy : (WholeReference.model rail154P).feasible rail154D y) :
    False := by
  obtain ⟨ho, hz, ht, hq⟩ := hy
  obtain ⟨_, _, _, _, hsync, _, _, _, hgap, _⟩ := ho
  have hrun : ∀ k : Train rail154P,
      y.enter k 1 ≤ 3 ∧
      y.enter k 1 = y.enter k 0 + 2 ∧
      0 ≤ y.cruiseSpeed k 0 := by
    intro k
    obtain ⟨_, _, hv, _, _, _, _, _, hlim, htime, _⟩ := ht k 0
    exact ⟨hlim, htime, hv⟩
  have hbefore : ∀ i j : Train rail154P,
      i ≠ j → y.first i j = true → False := by
    intro i j hij hf
    have heq := (hsync i j hij rfl).2.1 rfl
    have hl : y.leads i j 0 = true := heq.symm.trans hf
    have hg := (hgap i j hij rfl).2.1
    change (y.enter i 0 : ℝ) + 1 -
      (1 - bit (y.first i j)) * 10 ≤ (y.enter j 0 : ℝ) at hg
    norm_num [hf, bit] at hg
    have hn : y.enter i 0 + 1 ≤ y.enter j 0 := by
      exact_mod_cast hg
    obtain ⟨hui, hei, _⟩ := hrun i
    obtain ⟨huj, hej, hv⟩ := hrun j
    have ha : y.enter i 1 = 2 := by omega
    have hb : y.enter j 0 = 1 := by omega
    have hc : y.enter j 1 = 3 := by omega
    have hs0 : y.speed j 0 = 0 := (hz j).1
    have hs1 : y.speed j 1 = 0 := (hz j).2
    have hcheck : rail154D.checkPair i j 0 0 0 = true := by
      simp [rail154D, hij]
    have hs := (hq i j 0 0 0 hcheck).2.2.2.2.2
    change
      max (y.speed j 0) (max (y.cruiseSpeed j 0) (y.speed j 1)) / 1 +
        2 -
        (3 - bit (decide (y.speed j 0 ≤ y.cruiseSpeed j 0)) -
          bit (decide (y.speed j 1 ≤ y.cruiseSpeed j 0)) -
          (if y.enter j 0 ≤ y.enter i 1 then (1 : ℝ) else 0) *
          (if y.enter i 1 ≤ y.enter j 1 then (1 : ℝ) else 0) *
          bit (y.leads i j 0)) * 10 ≤
        (y.enter j 1 : ℝ) - (y.enter i 1 : ℝ) at hs
    norm_num [hs0, hs1, ha, hb, hc, hl, bit, hv,
      max_eq_left hv, max_eq_right hv] at hs
    linarith only [hs, hv]
  have hnone (i j : Train rail154P) (hij : i ≠ j) :
      y.first i j = false := by
    cases hf : y.first i j with
    | false => rfl
    | true => exact False.elim (hbefore i j hij hf)
  have hsum := (hsync 0 1 rail154Ne rfl).1
  norm_num [hnone 0 1 rail154Ne, hnone 1 0 rail154Ne.symm, bit] at hsum

theorem rail154ReferenceEmpty :
    ∀ (z : Plan rail154P) (v : Value rail154P),
      ¬ PlanGraph.Reachable (WholeReference.model rail154P) rail154D z v := by
  intro z v
  rintro ⟨y, hy, _, _⟩
  exact rail154ReferenceImpossible y hy

theorem verified :
    (WholeReference.model rail154P).accepts rail154D ∧
    rail154Original.accepts rail154D ∧
    PlanGraph.Reachable rail154Original rail154D
      (rail154View rail154D rail154Lift) 5 ∧
    (∀ (z : Plan rail154P) (v : Value rail154P),
      ¬ PlanGraph.Reachable (WholeReference.model rail154P) rail154D z v) ∧
    ¬ PlanGraph.Equivalent (WholeReference.model rail154P) rail154Original ∧
    (∀ m : ModelJudge.Model
        (Input rail154P) (Plan rail154P) (Value rail154P),
      PlanGraph.TransfersOn (fun d => d = rail154D) rail154Original m →
      ¬ PlanGraph.Equivalent (WholeReference.model rail154P) m) := by
  refine ⟨rail154ReferenceAccepts, rail154OriginalAccepts,
    rail154OriginalReachable, rail154ReferenceEmpty, ?_, ?_⟩
  · intro he
    have hr := (he.2 rail154D rail154ReferenceAccepts
      (rail154View rail154D rail154Lift) 5).mpr rail154OriginalReachable
    exact rail154ReferenceEmpty _ _ hr
  · intro m htransfer he
    have hm := htransfer rail154D rfl rail154Lift rail154LiftFeasible
    have hr := (he.2 rail154D rail154ReferenceAccepts
      (rail154Original.observe rail154D rail154Lift)
      (rail154Original.value rail154D rail154Lift)).mpr hm
    exact rail154ReferenceEmpty _ _ hr

end
#check _root_.verified
#print axioms verified
