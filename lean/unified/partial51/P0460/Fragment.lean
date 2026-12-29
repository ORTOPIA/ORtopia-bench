import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: initial_state, reachable_states, promised_day, earliest_arrival,
-- next_morning_inventory, outsourcing_rule, demand_merge_transition,
-- shortest_distance, delivered_quantity, delivery_reward, next_outsource_cost,
-- policy_value, objective
-- CLAIM: 三站两日，首日一托，全部留站，折现因子为 1/2。
-- 参考模型无条件接受该输入，公开空发运策略的参考价值为 -4/3。
-- 原稿递推强制该策略的价值为 -2/3，故任何满足所列必要片段的模型均不等价。
-- LINK: 第零日无班次，第一日所有异站直达，容量和长度均为一。
-- 每轮第零日确定收到从站零到站一、当日到期的一托，第一日无货。
-- 两日目录均只有空安排，恰好覆盖可达库存的全部物理可行调运。
-- 放货日等于承诺周期日，阈值为一，收入和外包单价为一，迟到单价为零。
-- 该输入属于公开业务域，旧货在第一日新货并入前全部转交。
-- 原稿把外包费放在折现括号内，参考 reward 则在当天直接扣除。
-- 下文保留原稿隐藏的班次最早到达日、最短里程、可达状态和策略价值函数。
-- 仅在两个具体早晨及其后继上要求原稿必要等式，不假设原稿的价值结论，
-- 不依赖方案编号别名、目录缺项或参考模型未检查的输入域限制。

open PhysicalFreight
open scoped BigOperators

noncomputable section

abbrev freightP460 : Parameter := ⟨3, 1, 2, 1⟩

def freightStock460 (t : Day freightP460) : Cargo freightP460 :=
  fun i d l => if t = 0 ∧ i = 0 ∧ d = 1 ∧ l = 0 then 1 else 0

def freightCap460 (t : Day freightP460) (i j : I freightP460) : ℕ :=
  if t = 0 then 0 else if i = j then 0 else 1

def freightDays460 (t : Day freightP460) (i j : I freightP460) : ℕ :=
  if i = j then 0 else if t = 0 then 2 else 1

def freightMiles460 (i j : I freightP460) : ℝ :=
  if i = j then 0 else 1

def freightZero460 : Move freightP460 := fun _ _ _ _ => 0

def freightPlan460 : Decision freightP460 := fun _ => freightZero460

def freightNext460 (s : S freightP460) : S freightP460 :=
  PhysicalFreight.next (p := freightP460) s

def freightInput460 : Input freightP460 where
  day := fun s => s
  stock := fun s => freightStock460 s
  start := 0
  capacity := freightCap460
  distance := fun _ _ => 1
  alt := fun i _ =>
    if i = 0 then (1, 2) else if i = 1 then (0, 2) else (0, 1)
  catalog := fun _ => {freightZero460}
  release := fun _ l => l
  manifest := fun t _ => freightStock460 t
  mass := fun _ _ => 1
  shortest := freightMiles460
  minDays := freightDays460
  threshold := 1
  unitRevenue := 1
  lateCost := 0
  outCost := 1
  discount := 1 / 2

theorem freightTwo460 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by
  decide

theorem freightDifferent460 : (0 : I freightP460) ≠ 1 := by
  decide

theorem freightDayDifferent460 : (1 : Day freightP460) ≠ 0 := by
  decide

theorem freightNextZero460 : freightNext460 0 = 1 := by
  rfl

theorem freightNextOne460 : freightNext460 1 = 0 := by
  rfl

theorem freightOneSum460 (f : O freightP460 → ℝ) :
    (∑ o, f o) = f 0 := by
  rw [Finset.sum_eq_single (0 : O freightP460)]
  · intro o _ ho
    exact (ho (Subsingleton.elim _ _)).elim
  · simp

theorem freightDiagonal460 (t : Day freightP460) (i : I freightP460)
    (l : Day freightP460) : freightStock460 t i i l = 0 := by
  unfold freightStock460
  apply if_neg
  rintro ⟨_, hi, hj, _⟩
  exact freightDifferent460 (hi.symm.trans hj)

theorem freightPaths460 (t : Day freightP460) (i j : I freightP460) :
    paths freightInput460 (freightDays460 t i j) t i j ∧
    ∀ n, paths freightInput460 n t i j → freightDays460 t i j ≤ n := by
  by_cases hij : i = j
  · subst j
    rw [show freightDays460 t i i = 0 by simp [freightDays460]]
    exact ⟨by simp [paths], fun n _ => Nat.zero_le n⟩
  by_cases ht : t = 0
  · subst t
    rw [show freightDays460 0 i j = 2 by simp [freightDays460, hij]]
    constructor
    · rw [paths]
      refine ⟨i, Or.inl rfl, ?_⟩
      rw [paths]
      refine ⟨j, Or.inr ?_, ?_⟩
      · change 0 < freightCap460 1 i j
        simp [freightCap460, freightDayDifferent460, hij]
      · simp [paths]
    · intro n hn
      cases n with
      | zero =>
        rw [paths] at hn
        exact (hij hn).elim
      | succ n =>
        cases n with
        | zero =>
          rw [paths] at hn
          obtain ⟨z, hz, hlast⟩ := hn
          rw [paths] at hlast
          rcases hz with hi | hi
          · exact (hij (hi.trans hlast)).elim
          · change 0 < freightCap460 0 i z at hi
            simp [freightCap460] at hi
        | succ n =>
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  · rw [show freightDays460 t i j = 1 by simp [freightDays460, hij, ht]]
    constructor
    · rw [paths]
      refine ⟨j, Or.inr ?_, ?_⟩
      · change 0 < freightCap460 t i j
        simp [freightCap460, ht, hij]
      · simp [paths]
    · intro n hn
      cases n with
      | zero =>
        rw [paths] at hn
        exact (hij hn).elim
      | succ n =>
        exact Nat.succ_le_succ (Nat.zero_le n)

theorem freightFlatNonnegative460 (zs : List (I freightP460))
    (i j : I freightP460) (c : ℝ)
    (h : flatPath freightInput460 zs i j c) : 0 ≤ c := by
  induction zs generalizing i c with
  | nil =>
    rw [flatPath] at h
    exact le_of_eq h.2.symm
  | cons z zs ih =>
    rw [flatPath] at h
    have hh : 0 ≤ c - 1 := ih z _ h.2
    exact le_trans zero_le_one (sub_nonneg.mp hh)

theorem freightMetric460 : metricOK freightInput460 := by
  refine ⟨freightPaths460, ?_⟩
  intro i j
  change (∃ zs, flatPath freightInput460 zs i j (freightMiles460 i j)) ∧
    ∀ zs c, flatPath freightInput460 zs i j c → freightMiles460 i j ≤ c
  by_cases hij : i = j
  · rw [show freightMiles460 i j = 0 by simp [freightMiles460, hij]]
    constructor
    · refine ⟨[], ?_⟩
      rw [flatPath]
      exact ⟨hij, rfl⟩
    · intro zs c h
      exact freightFlatNonnegative460 zs i j c h
  · rw [show freightMiles460 i j = 1 by simp [freightMiles460, hij]]
    constructor
    · refine ⟨[j], ?_⟩
      rw [flatPath]
      refine ⟨⟨1, ?_⟩, ?_⟩
      · change 0 < freightCap460 1 i j
        simp [freightCap460, freightDayDifferent460, hij]
      · rw [flatPath]
        exact ⟨rfl, sub_self (1 : ℝ)⟩
    · intro zs c hc
      cases zs with
      | nil =>
        rw [flatPath] at hc
        exact (hij hc.1).elim
      | cons z zs =>
        rw [flatPath] at hc
        have h : 0 ≤ c - 1 :=
          freightFlatNonnegative460 zs z j _ hc.2
        exact sub_nonneg.mp h

theorem freightAge460 (l : Day freightP460) :
    age (p := freightP460) l l = 0 := by
  rcases freightTwo460 l with rfl | rfl <;> rfl

theorem freightOut460 (t : Day freightP460) (j d : I freightP460)
    (l : Day freightP460) (hjd : j ≠ d) :
    outsourced freightInput460 t j d l := by
  change age (p := freightP460) l l + 1 ≤
    age (p := freightP460) t l +
      freightDays460 (PhysicalFreight.next (p := freightP460) t) j d
  rw [freightAge460]
  have hd :
      1 ≤ freightDays460 (PhysicalFreight.next (p := freightP460) t) j d := by
    unfold freightDays460
    rw [if_neg hjd]
    split <;> decide
  exact le_trans hd (Nat.le_add_left _ _)

theorem freightCarry460 (s : S freightP460) (a : Move freightP460)
    (j d : I freightP460) (l : Day freightP460) :
    carry freightInput460 s a j d l = 0 := by
  unfold carry
  by_cases hjd : j = d
  · exact if_pos (Or.inl hjd)
  · exact if_pos (Or.inr (freightOut460 s j d l hjd))

theorem freightSuccessor460 (s : S freightP460) (a : Move freightP460)
    (o : O freightP460) (z : S freightP460) :
    successor freightInput460 s a o z ↔ z = freightNext460 s := by
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    intro i d l
    change freightStock460 z i d l =
      carry freightInput460 s a i d l + freightStock460 z i d l
    rw [freightCarry460, Nat.zero_add]

theorem freightAction460 (s : S freightP460) :
    actionOK freightInput460 s freightZero460 := by
  simp [actionOK, freightInput460, freightZero460]

theorem freightClosed460 : PhysicalFreight.closed freightInput460 := by
  have hinit : initial freightInput460 0 := ⟨rfl, 0, rfl⟩
  refine ⟨hinit, ?_, ?_, ?_, ?_⟩
  · intro s t h
    change (s, freightStock460 s) = (t, freightStock460 t) at h
    exact (Prod.mk.inj h).1
  · intro o
    exact ⟨0, rfl, rfl⟩
  · intro s a _
    constructor
    · intro o
      exact ⟨freightNext460 s,
        (freightSuccessor460 s a o (freightNext460 s)).mpr rfl⟩
    · intro i d l h
      rw [freightCarry460] at h
      exact (Nat.lt_irrefl 0 h).elim
  · intro s
    refine ⟨0, hinit, ?_⟩
    rcases freightTwo460 s with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
        ⟨freightZero460, 0, freightAction460 0,
          (freightSuccessor460 0 freightZero460 0 1).mpr rfl⟩

theorem freightAccepts460 :
    (WholeReference.model freightP460).accepts freightInput460 := by
  refine ⟨?_, ?_, freightMetric460, freightClosed460, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < 1 / 2
    norm_num
  · change (1 : ℝ) / 2 < 1
    norm_num
  · intro t
    refine ⟨freightOneSum460 (fun _ => 1), ?_, ?_⟩
    · intro o
      exact zero_lt_one
    · change freightZero460 ∈ ({freightZero460} : Finset (Move freightP460))
      exact Finset.mem_singleton_self _
  · intro t i
    change freightCap460 t i i = 0
    simp [freightCap460]
  · intro t o i d l h
    change 0 < freightStock460 t i d l at h
    change i ≠ d ∧ t = l
    unfold freightStock460 at h
    split at h
    · rename_i he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨freightDifferent460, rfl⟩
    · exact (Nat.lt_irrefl 0 h).elim
  · intro s i l
    exact freightDiagonal460 s i l

-- 对任意每托计价函数，库存总和只可能有一个非零项。

theorem freightStockSum460 (s : S freightP460)
    (f : I freightP460 → I freightP460 → Day freightP460 → ℝ) :
    (∑ i, ∑ d, ∑ l, (freightStock460 s i d l : ℝ) * f i d l) =
      if s = 0 then f 0 1 0 else 0 := by
  by_cases hs : s = 0
  · rw [if_pos hs, Finset.sum_eq_single (0 : I freightP460)]
    · rw [Finset.sum_eq_single (1 : I freightP460)]
      · rw [Finset.sum_eq_single (0 : Day freightP460)]
        · simp [freightStock460, hs]
        · intro l _ hl
          simp [freightStock460, hl]
        · simp
      · intro d _ hd
        simp [freightStock460, hd]
      · simp
    · intro i _ hi
      simp [freightStock460, hi]
    · simp
  · simp [freightStock460, hs]

theorem freightFlowSum460 (s : S freightP460)
    (f : I freightP460 → I freightP460 → Day freightP460 → ℝ) :
    (∑ i, ∑ j, ∑ d, ∑ l,
      (flow freightInput460 s freightZero460 i j d l : ℝ) * f j d l) =
      if s = 0 then f 0 1 0 else 0 := by
  calc
    _ = ∑ i, ∑ d, ∑ l, (freightStock460 s i d l : ℝ) * f i d l := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [flow, freightInput460, freightZero460]
      · intro j _ hj
        simp [flow, Ne.symm hj, freightZero460]
      · simp
    _ = _ := freightStockSum460 s f

theorem freightReward460 (s : S freightP460) :
    reward freightInput460 s freightZero460 =
      if s = 0 then (-1 : ℝ) else 0 := by
  unfold reward
  rw [freightFlowSum460 s]
  rw [if_neg freightDifferent460,
    if_pos (freightOut460 (freightInput460.day s) 0 1 0 freightDifferent460)]
  change (if s = 0 then -(1 : ℝ) * freightMiles460 0 1 else 0) = _
  simp [freightMiles460, freightDifferent460]

def freightWorth460 (s : S freightP460) : ℝ :=
  if s = 0 then -4 / 3 else -2 / 3

def freightPolicy460 : Policy freightP460 where
  choose := freightPlan460
  worth := freightWorth460

theorem freightFeasible460 :
    (WholeReference.model freightP460).feasible freightInput460 freightPolicy460 := by
  classical
  intro s
  refine ⟨freightAction460 s, ?_⟩
  change freightWorth460 s =
    reward freightInput460 s freightZero460 + (1 / 2 : ℝ) *
      (∑ o : O freightP460, (1 : ℝ) *
        ∑ z : S freightP460,
          if successor freightInput460 s freightZero460 o z
          then freightWorth460 z else 0)
  rw [freightReward460, freightOneSum460, one_mul,
    Finset.sum_eq_single (freightNext460 s)]
  · rw [if_pos ((freightSuccessor460 s freightZero460 0
      (freightNext460 s)).mpr rfl)]
    rcases freightTwo460 s with rfl | rfl
    · rw [freightNextZero460]
      norm_num [freightWorth460, freightDayDifferent460]
    · rw [freightNextOne460]
      norm_num [freightWorth460, freightDayDifferent460]
  · intro z _ hz
    exact if_neg (fun h =>
      hz ((freightSuccessor460 s freightZero460 0 z).mp h))
  · simp

theorem freightReferencePoint460 :
    PlanGraph.Reachable (WholeReference.model freightP460)
      freightInput460 freightPlan460 ((-4 : ℝ) / 3) := by
  refine ⟨freightPolicy460, freightFeasible460, rfl, ?_⟩
  change freightWorth460 0 = (-4 : ℝ) / 3
  simp [freightWorth460]

-- 以下为原稿片段。实际日取两个代表日零和一。
-- 班次路径按原稿逐程记录发车日、下一站选项以及严格增加的作业日。
-- 本例所有异站对均有第一日直达班次，最早到达日为有限整数。

def freightCycle460 (n : ℕ) : Day freightP460 :=
  ⟨n % 2, Nat.mod_lt _ (by decide : 0 < 2)⟩

def freightTrip460 (start : ℕ) (j d : I freightP460) (finish : ℕ) : Prop :=
  ∃ (k : ℕ) (v : ℕ → I freightP460) (u : ℕ → ℕ),
    1 ≤ k ∧ v 0 = j ∧ v k = d ∧ u k = finish ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ k →
      start ≤ u a ∧
      (a < k → u a < u (a + 1)) ∧
      0 < freightInput460.capacity (freightCycle460 (u a))
        (v (a - 1)) (v a) ∧
      (v a = (freightInput460.alt (v (a - 1)) d).1 ∨
        v a = (freightInput460.alt (v (a - 1)) d).2)

theorem freightTripBound460 (start : ℕ) (j d : I freightP460)
    (finish : ℕ) (h : freightTrip460 start j d finish) :
    start ≤ finish := by
  obtain ⟨k, v, u, hk, _, _, he, ht⟩ := h
  have hb := (ht k hk le_rfl).1
  rw [he] at hb
  exact hb

-- 本实例中 e = ρ(d,l) = l，故承诺日的第二个模项为零。
-- 保留整数模运算，允许第零日观测到上一轮的承诺日。

def freightDue460 (s : S freightP460) (l : Day freightP460) : ℤ :=
  (s.val : ℤ) - (((s.val : ℤ) - (l.val : ℤ)) % 2) +
    (((l.val : ℤ) - (l.val : ℤ)) % 2)

theorem freightDueBound460 (s : S freightP460) (l : Day freightP460) :
    freightDue460 s l ≤ (s.val : ℤ) := by
  rcases freightTwo460 s with rfl | rfl <;>
    rcases freightTwo460 l with rfl | rfl <;> decide

-- 隐藏函数允许在其他早晨任意延拓，只对已经证明可达的早晨使用递推。

structure FreightLift460 where
  seen : Day freightP460 → Cargo freightP460 → Prop
  arrival : S freightP460 → I freightP460 → I freightP460 → ℕ
  miles : I freightP460 → I freightP460 → ℝ
  worth : Day freightP460 → Cargo freightP460 → ℝ

def freightSeen460 (w : FreightLift460) (s : S freightP460) : Prop :=
  w.seen s (freightStock460 s)

def freightOriginalWorth460 (w : FreightLift460) (s : S freightP460) : ℝ :=
  w.worth s (freightStock460 s)

-- 以下各数量直接将公开策略的调运矩阵代入原稿等式。

def freightTemporary460 (s : S freightP460) (j d : I freightP460)
    (l : Day freightP460) : ℕ :=
  if j ≠ d then
    freightStock460 s j d l - (∑ k, freightPlan460 s j k d l) +
      (∑ i, freightPlan460 s i j d l)
  else 0

def freightHanded460 (w : FreightLift460) (s : S freightP460)
    (j d : I freightP460) (l : Day freightP460) : ℕ :=
  (if 0 < freightTemporary460 s j d l ∧
      freightDue460 s l + 1 ≤ (w.arrival s j d : ℤ)
    then 1 else 0) * freightTemporary460 s j d l

def freightAfter460 (w : FreightLift460) (s : S freightP460)
    (o : O freightP460) : Cargo freightP460 :=
  fun j d l =>
    freightTemporary460 s j d l - freightHanded460 w s j d l +
      freightInput460.manifest (freightNext460 s) o j d l

def freightDelivered460 (s : S freightP460) (d : I freightP460)
    (l : Day freightP460) : ℕ :=
  ∑ i, freightPlan460 s i d d l

def freightIncome460 (s : S freightP460) : ℝ :=
  ∑ d, ∑ l, (freightDelivered460 s d l : ℝ) *
    (freightInput460.unitRevenue - freightInput460.lateCost *
      (((s.val : ℤ) - freightDue460 s l).toNat : ℝ))

def freightCharge460 (w : FreightLift460) (s : S freightP460) : ℝ :=
  freightInput460.outCost *
    (∑ j, ∑ d, ∑ l, w.miles j d * (freightHanded460 w s j d l : ℝ))

-- shortest_distance 在本实例的每条异站有向边长度均为一，
-- 所有这些边且仅这些边在某个周期日有正班次，故可复用 flatPath。
-- policy_value 保留原稿括号，转交费用与后续价值一起折现。
-- reported 是给定策略从指定初态开始的原稿价值。

structure FreightFragment460 (w : FreightLift460) (value : ℝ) : Prop where
  root : freightSeen460 w 0
  earliest : ∀ s, freightSeen460 w s → ∀ j d, j ≠ d →
    freightTrip460 (s.val + 1) j d (w.arrival s j d) ∧
    ∀ u, freightTrip460 (s.val + 1) j d u → w.arrival s j d ≤ u
  shortest : ∀ j d,
    (∃ zs, flatPath freightInput460 zs j d (w.miles j d)) ∧
    ∀ zs c, flatPath freightInput460 zs j d c → w.miles j d ≤ c
  closure : ∀ s, freightSeen460 w s → ∀ o,
    w.seen (freightNext460 s) (freightAfter460 w s o)
  policy : ∀ s, freightSeen460 w s →
    freightOriginalWorth460 w s =
      freightIncome460 s + freightInput460.discount *
        ((∑ o : O freightP460, freightInput460.mass (freightNext460 s) o *
          w.worth (freightNext460 s) (freightAfter460 w s o)) -
          freightCharge460 w s)
  reported : value = freightOriginalWorth460 w 0

theorem freightTemporaryEq460 (s : S freightP460) (j d : I freightP460)
    (l : Day freightP460) :
    freightTemporary460 s j d l = freightStock460 s j d l := by
  by_cases hjd : j = d
  · subst j
    simp [freightTemporary460, freightDiagonal460]
  · simp [freightTemporary460, hjd, freightPlan460, freightZero460]

theorem freightHandedEq460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) (s : S freightP460)
    (hs : freightSeen460 w s) (j d : I freightP460) (l : Day freightP460) :
    freightHanded460 w s j d l = freightTemporary460 s j d l := by
  unfold freightHanded460
  by_cases hz : freightTemporary460 s j d l = 0
  · simp [hz]
  have hjd : j ≠ d := by
    intro he
    apply hz
    simp [freightTemporary460, he]
  have hb : s.val + 1 ≤ w.arrival s j d :=
    freightTripBound460 _ _ _ _ (h.earliest s hs j d hjd).1
  have hp : freightDue460 s l + 1 ≤ (w.arrival s j d : ℤ) := by
    apply le_trans (add_le_add (freightDueBound460 s l) (le_refl (1 : ℤ)))
    exact_mod_cast hb
  rw [if_pos ⟨Nat.pos_of_ne_zero hz, hp⟩, one_mul]

theorem freightAfterEq460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) (s : S freightP460)
    (hs : freightSeen460 w s) (o : O freightP460) :
    freightAfter460 w s o = freightStock460 (freightNext460 s) := by
  funext j d l
  change freightTemporary460 s j d l - freightHanded460 w s j d l +
    freightStock460 (freightNext460 s) j d l =
      freightStock460 (freightNext460 s) j d l
  rw [freightHandedEq460 h s hs, Nat.sub_self, Nat.zero_add]

theorem freightIncomeEq460 (s : S freightP460) :
    freightIncome460 s = 0 := by
  simp [freightIncome460, freightDelivered460, freightPlan460, freightZero460]

theorem freightMilesEq460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) (j d : I freightP460) :
    w.miles j d = freightMiles460 j d := by
  obtain ⟨⟨zs, hz⟩, hmin⟩ := h.shortest j d
  obtain ⟨⟨ys, hy⟩, hmin'⟩ := freightMetric460.2 j d
  exact le_antisymm (hmin ys _ hy) (hmin' zs _ hz)

theorem freightChargeEq460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) (s : S freightP460)
    (hs : freightSeen460 w s) :
    freightCharge460 w s = if s = 0 then (1 : ℝ) else 0 := by
  have hsum :
      (∑ j, ∑ d, ∑ l, w.miles j d * (freightHanded460 w s j d l : ℝ)) =
      ∑ j, ∑ d, ∑ l, (freightStock460 s j d l : ℝ) * w.miles j d := by
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro d _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [freightHandedEq460 h s hs, freightTemporaryEq460, mul_comm]
  unfold freightCharge460
  rw [hsum, freightStockSum460 s (fun j d _ => w.miles j d),
    freightMilesEq460 h 0 1]
  change (1 : ℝ) * (if s = 0 then freightMiles460 0 1 else 0) = _
  rw [one_mul, show freightMiles460 0 1 = 1 by
    simp [freightMiles460, freightDifferent460]]

theorem freightOriginalRecursion460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) (s : S freightP460)
    (hs : freightSeen460 w s) :
    freightOriginalWorth460 w s =
      0 + (1 / 2 : ℝ) *
        (1 * freightOriginalWorth460 w (freightNext460 s) -
          (if s = 0 then 1 else 0)) := by
  have he := h.policy s hs
  rw [freightIncomeEq460, freightOneSum460, freightAfterEq460 h s hs,
    freightChargeEq460 h s hs] at he
  exact he

-- 先由原稿清除与合并公式确定后继，再由闭包得到第二个早晨可达。
-- 两条价值等式的唯一初态分量为 -2/3。

theorem freightOriginalValue460 {w : FreightLift460} {value : ℝ}
    (h : FreightFragment460 w value) : value = (-2 : ℝ) / 3 := by
  have h1 : freightSeen460 w 1 := by
    have hc := h.closure 0 h.root 0
    rw [freightAfterEq460 h 0 h.root, freightNextZero460] at hc
    exact hc
  have e0 := freightOriginalRecursion460 h 0 h.root
  have e1 := freightOriginalRecursion460 h 1 h1
  rw [freightNextZero460, if_pos (rfl : (0 : S freightP460) = 0)] at e0
  rw [freightNextOne460, if_neg freightDayDifferent460] at e1
  rw [h.reported]
  linarith only [e0, e1]

-- 对候选模型的唯一要求是其任一空发运公开决策的可行提升
-- 都能提供原稿上述必要片段的隐藏量。候选的原始决策类型任意。
-- 结论排除整个公开决策与价值联合图的等价性。

theorem verified :
    (WholeReference.model freightP460).accepts freightInput460 ∧
    PlanGraph.Reachable (WholeReference.model freightP460)
      freightInput460 freightPlan460 ((-4 : ℝ) / 3) ∧
    ∀ m : ModelJudge.Model (WholeReference.Input freightP460)
        (WholeReference.Plan freightP460) (WholeReference.Value freightP460),
      (∀ x : m.Raw freightInput460,
        m.feasible freightInput460 x →
        m.observe freightInput460 x = freightPlan460 →
        ∃ w : FreightLift460, FreightFragment460 w (m.value freightInput460 x)) →
      ¬ PlanGraph.Equivalent (WholeReference.model freightP460) m := by
  refine ⟨freightAccepts460, freightReferencePoint460, ?_⟩
  intro m hm heq
  have hr := (heq.2 freightInput460 freightAccepts460
    freightPlan460 ((-4 : ℝ) / 3)).mp freightReferencePoint460
  obtain ⟨x, hx, hp, hv⟩ := hr
  obtain ⟨w, hw⟩ := hm x hx hp
  have hbad : (-4 : ℝ) / 3 = (-2 : ℝ) / 3 :=
    hv.symm.trans (freightOriginalValue460 hw)
  norm_num at hbad

end
#check _root_.verified
#print axioms verified
