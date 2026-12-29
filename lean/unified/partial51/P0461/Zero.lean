import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- TYPE: necessary
-- IDS: def_Tk, c_domains, c_start_once, c_chef_plan_recover, c_hist_start_fix, def_past_ext, tr_I, tr_psi, tr_Theta, tr_tr, tr_final, pol_x
-- CLAIM: 取一名厨师、一辆车、一种食品，空历史和单订单历史各占一半。订单在 1/2 下单，备餐时长 0，截止 3/2，运营结束 3。参考模型允许第 1 期开工、第 2 期出发，目标值为 0。原式末次决策的开工求和及计划恢复迫使该订单的公开开工期为 2 或 3，故任何保留该片段的模型都不与参考模型图等价。
-- LINK: 这是公开一般有限需求域内的实例，不使用自备实例或两波特例。末次待运集合由实际参考状态转移算出。原式 c_start_once 只在当前时段集合求和，c_chef_plan_recover 也只从该集合恢复计划。历史延伸并未改变这两个求和及恢复范围。证明量化所有隐藏开工指标、恢复序列及两种自然数起点，不依赖期后指标的解释。另验证第 2 期开工的参考计划及其原式片段见证。

open WholeReference
open MeasureTheory
open Classical
open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 1800000

abbrev par461 : Parameter :=
  { foods := 1
    chefs := 1
    vehicles := 1
    Id := Unit
    Location := Nat
    Sample := Bool
    space := ⊤ }

def order461 : Order par461 :=
  ⟨(), 0, 1 / 2, 0, 1⟩

def half461 (b : par461.Sample) : Measure par461.Sample :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac b

def data461 : Input par461 :=
  { team := fun _ => 0
    horizon := 3
    cutoff := 3 / 2
    capacity := 1
    fresh := fun _ => 1
    promise := 3
    drive := fun _ _ => 0
    history := fun b => if b then [order461] else []
    law := half461 true + half461 false
    stateSpace := ⊤
    actionSpace := ⊤
    twoWave := false }

theorem probability461 : IsProbabilityMeasure data461.law := by
  constructor
  have h : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  change (half461 true + half461 false) Set.univ = 1
  simpa only [Measure.add_apply, half461, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one] using h

theorem mass461 (b : par461.Sample) :
    data461.law {b} = (2 : ℝ≥0∞)⁻¹ := by
  haveI : MeasurableSingletonClass par461.Sample :=
    ⟨fun _ => by trivial⟩
  change (half461 true + half461 false) {b} = _
  cases b <;>
    simp [half461, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply, Set.indicator, smul_eq_mul]

theorem accepts461 : (model par461).accepts data461 := by
  change legal data461
  refine ⟨probability461, by norm_num [data461],
    by norm_num [data461], fun _ _ => le_rfl, ?_, ?_⟩
  · intro b
    cases b <;> norm_num [data461, order461, List.pairwise_cons]
  · intro h
    change false = true at h
    contradiction

def empty461 : Schedule par461 :=
  ⟨fun _ => none, fun _ => []⟩

def trip461 : Trip par461 :=
  ⟨2, [order461]⟩

def serve461 (a : ℕ) : Schedule par461 :=
  ⟨fun i => if i = order461 then some (0, a) else none,
   fun _ => [trip461]⟩

def policy461 (a : ℕ) : Plan par461 :=
  fun s => if order461 ∈ s.pending then serve461 a else empty461

def witness461 : Witness par461 :=
  ⟨fun _ => 2, fun _ _ => 2, fun _ _ _ => false⟩

def idle461 : State par461 :=
  ⟨3 / 2, ∅, empty461, fun _ => some (3 / 2)⟩

def first461 : State par461 :=
  ⟨1 / 2, {order461}, empty461, fun _ => some (1 / 2)⟩

def last461 (a : ℕ) : State par461 :=
  ⟨3 / 2, {order461}, serve461 a, fun _ => some (3 / 2)⟩

theorem union461 (f : Vehicle par461 → Finset (Order par461)) :
    Finset.univ.biUnion f = f 0 := by
  apply Finset.ext
  intro i
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, _, h⟩
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    exact h
  · intro h
    exact ⟨0, Finset.mem_univ _, h⟩

theorem job461 (a : ℕ) (i : Order par461) (c : Chef par461) (t : ℕ) :
    (serve461 a).job i = some (c, t) ↔
      i = order461 ∧ c = 0 ∧ t = a := by
  by_cases h : i = order461
  · subst i
    simp [serve461, eq_comm]
  · simp [serve461, h]

theorem carries461 (a : ℕ) (v : Vehicle par461) (t : ℕ) :
    carries (serve461 a) order461 v t ↔ t = 2 := by
  simp [carries, serve461, trip461, eq_comm]

theorem startState461 (a : ℕ) :
    policy461 a (initial data461) = empty461 := by
  simp [policy461, initial]

theorem firstAction461 (a : ℕ) :
    policy461 a first461 = serve461 a := by
  simp [policy461, first461]

theorem lastAction461 (a : ℕ) :
    policy461 a (last461 a) = serve461 a := by
  simp [policy461, last461]

theorem emptyStep461 (a : ℕ) :
    stage data461 (policy461 a) false 1 = idle461 := by
  change advance data461 (initial data461)
    (policy461 a (initial data461)) none = idle461
  rw [startState461]
  norm_num [advance, initial, idle461, empty461, data461,
    ready, nextBack, allStops, union461, max_def]

theorem firstStep461 (a : ℕ) :
    stage data461 (policy461 a) true 1 = first461 := by
  change advance data461 (initial data461)
    (policy461 a (initial data461)) (some order461) = first461
  rw [startState461]
  norm_num [advance, initial, first461, empty461, data461,
    order461, ready, nextBack, allStops, union461, max_def]

theorem finalStep461 (a : ℕ) :
    stage data461 (policy461 a) true 2 = last461 a := by
  change advance data461 (stage data461 (policy461 a) true 1)
    (policy461 a (stage data461 (policy461 a) true 1)) none = last461 a
  rw [firstStep461, firstAction461]
  have keep (i : Order par461) :
      (if i = order461 then
        (if i = order461 then some ((0 : Chef par461), a) else none)
       else none) =
      (if i = order461 then some ((0 : Chef par461), a) else none) := by
    by_cases h : i = order461 <;> simp [h]
  norm_num [advance, first461, last461, serve461, trip461,
    data461, ready, nextBack, allStops, union461, max_def, keep]

theorem states461 (a : ℕ) (b : par461.Sample) (k : ℕ)
    (hk : k ≤ finalIndex data461 b) :
    stage data461 (policy461 a) b k = initial data461 ∨
    stage data461 (policy461 a) b k = idle461 ∨
    stage data461 (policy461 a) b k = first461 ∨
    stage data461 (policy461 a) b k = last461 a := by
  cases b
  · change k ≤ 1 at hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (emptyStep461 a))
  · change k ≤ 2 at hk
    have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (firstStep461 a)))
    · exact Or.inr (Or.inr (Or.inr (finalStep461 a)))

def good461 (a : ℕ) (s : State par461) (e : Prop) : Prop :=
  physical data461 s ∧
    ∃ w, kitchen data461 s (policy461 a s) w ∧
      fleet data461 s (policy461 a s) w e

theorem idleGood461 (a : ℕ) (s : State par461) (e : Prop)
    (h0 : 0 ≤ s.now) (hc : s.now ≤ 3 / 2)
    (hp : s.pending = ∅) (hx : s.prior = empty461)
    (hr : ∀ v, ready s v = s.now) :
    good461 a s e := by
  have h3 : s.now ≤ 3 := by linarith
  have act : policy461 a s = empty461 := by
    simp [policy461, hp]
  unfold good461
  rw [act]
  refine ⟨⟨h0, hc, ?_, ?_, ?_⟩, witness461, ?_, ?_⟩
  · intro v
    rw [hr]
    exact ⟨le_rfl, h3⟩
  · simp [hx, empty461]
  · simp [hx, empty461]
  · simp [kitchen, hp, hx, empty461]
  · have h2 : s.now ≤ 2 := by linarith
    norm_num [fleet, hp, empty461, allStops, witness461, data461, h2]

theorem loadedGood461 (a : ℕ) (ha : a = 1 ∨ a = 2)
    (s : State par461) (e : Prop)
    (h0 : 0 ≤ s.now) (hc : s.now ≤ 3 / 2)
    (hp : s.pending = {order461})
    (hr : ∀ v, ready s v = s.now)
    (hprior : (s.prior = empty461 ∧ s.now < 1) ∨
      s.prior = serve461 a) :
    good461 a s e := by
  have h₂ : s.now ≤ 2 := by linarith
  have h3 : s.now ≤ 3 := by linarith
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (show 1 ≤ a by omega)
  have ha2 : (a : ℝ) ≤ 2 := by
    exact_mod_cast (show a ≤ 2 by omega)
  have hgrid : grid data461 order461.placed a := by
    rcases ha with rfl | rfl <;> norm_num [grid, data461, order461]
  have act : policy461 a s = serve461 a := by
    simp [policy461, hp]
  unfold good461
  rw [act]
  refine ⟨?_, witness461, ?_, ?_⟩
  · refine ⟨h0, hc, ?_, ?_, ?_⟩
    · intro v
      rw [hr]
      exact ⟨le_rfl, h3⟩
    · intro i c t hij
      rcases hprior with ⟨he, _⟩ | hw
      · simp [he, empty461] at hij
      · rw [hw] at hij
        obtain ⟨hi, hc0, ht⟩ := (job461 a i c t).mp hij
        subst i
        subst c
        subst t
        exact ⟨by simp [hp], hgrid⟩
    · intro v r h
      rcases hprior with ⟨he, _⟩ | hw
      · simp [he, empty461] at h
      · rw [hw] at h
        have heq : r = trip461 := List.mem_singleton.mp h
        subst r
        norm_num [grid, trip461, data461, h₂]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = order461 <;> simp [serve461, hp, hi]
    · intro i c t hij
      obtain ⟨hi, hc0, ht⟩ := (job461 a i c t).mp hij
      subst i
      subst c
      subst t
      refine ⟨rfl, hgrid, ?_, ?_, ?_, ?_⟩
      · intro hlt
        rcases hprior with ⟨_, he⟩ | hw
        · exact False.elim ((not_lt_of_ge (le_trans he.le ha1)) hlt)
        · simp [hw, serve461]
      · intro _
        change (1 : ℝ) / 2 < (a : ℝ)
        linarith
      · intro v r h
        have heq := (carries461 a v r).mp h
        subst r
        norm_num [order461]
        omega
      · change (2 : ℝ) - ((a : ℝ) + 0) ≤ 1
        linarith
    · intro i c t hij _
      rcases hprior with ⟨he, _⟩ | hw
      · simp [he, empty461] at hij
      · rw [hw] at hij
        exact hij
    · intro i j c t hi hj
      exact ((job461 a i c t).mp hi).1.trans
        ((job461 a j c t).mp hj).1.symm
    · intro i j c u t hi hj hut
      have hu := ((job461 a i c u).mp hi).2.2
      have ht := ((job461 a j c t).mp hj).2.2
      omega
    · intro c i _ _ u t _ gt hut
      rw [hp, Finset.sum_singleton]
      have hprep : order461.prep = 0 := rfl
      rw [hprep]
      refine le_trans (b := (t : ℝ)) ?_ ?_
      · split
        · simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_lt hut)
        · exact Nat.cast_nonneg _
      · split
        · exact le_rfl
        · exact gt.2.2
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      change [trip461].Pairwise (fun r q => r.depart < q.depart) ∧
        (allStops [trip461]).Nodup ∧ _
      refine ⟨by simp, by simp [allStops, trip461], ?_⟩
      intro r h
      have heq : r = trip461 := List.mem_singleton.mp h
      subst r
      norm_num [grid, hr, trip461, adjacentList, hp, order461,
        data461, h₂]
    · intro i hi
      rw [hp, Finset.mem_singleton] at hi
      subst i
      refine ⟨0, ?_, ?_⟩
      · simp [serve461, allStops, trip461]
      · intro v _
        exact Subsingleton.elim _ _
    · intro i _
      exact ⟨h₂, by norm_num [data461, witness461]⟩
    · intro v t _
      by_cases ht : t = 2
      · subst t
        norm_num [hp, Finset.filter_singleton, carries461,
          witness461, bit, data461, h₂]
      · norm_num [hp, Finset.filter_singleton, carries461,
          witness461, bit, data461, h₂, ht]
    · intro t _ i hi j hj hij
      rw [hp, Finset.mem_singleton] at hi hj
      exact (hij (hi.trans hj.symm)).elim

theorem stageGood461 (a : ℕ) (ha : a = 1 ∨ a = 2)
    (b : par461.Sample) (k : ℕ) (hk : k ≤ finalIndex data461 b) :
    good461 a (stage data461 (policy461 a) b k)
      (0 < k ∧ k < finalIndex data461 b) := by
  rcases states461 a b k hk with h | h | h | h
  · rw [h]
    refine idleGood461 a _ _ ?_ ?_ rfl rfl (fun _ => rfl)
    · exact le_rfl
    · norm_num [initial]
  · rw [h]
    refine idleGood461 a _ _ ?_ le_rfl rfl rfl (fun _ => rfl)
    norm_num [idle461]
  · rw [h]
    refine loadedGood461 a ha _ _ ?_ ?_ rfl (fun _ => rfl) ?_
    · norm_num [first461]
    · norm_num [first461]
    · exact Or.inl ⟨rfl, by norm_num [first461]⟩
  · rw [h]
    refine loadedGood461 a ha _ _ ?_ le_rfl rfl
      (fun _ => rfl) (Or.inr rfl)
    norm_num [last461]

theorem emptyCost461 : cost data461 empty461 = 0 := by
  simp [cost, empty461]

theorem serveCost461 (a : ℕ) : cost data461 (serve461 a) = 0 := by
  norm_num [cost, serve461, trip461, delay, data461, order461, max_def]

theorem cumulative461 (a : ℕ) :
    cumulative data461 (policy461 a) = fun _ => 0 := by
  funext b
  unfold cumulative
  apply Finset.sum_eq_zero
  intro k hk
  have hle : k ≤ finalIndex data461 b :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change cost data461 (policy461 a (stage data461 (policy461 a) b k)) -
    cost data461 (stage data461 (policy461 a) b k).prior = 0
  have hact (s : State par461) : cost data461 (policy461 a s) = 0 := by
    unfold policy461
    split
    · exact serveCost461 a
    · exact emptyCost461
  have hold : cost data461 (stage data461 (policy461 a) b k).prior = 0 := by
    rcases states461 a b k hle with h | h | h | h <;> rw [h]
    · exact emptyCost461
    · exact emptyCost461
    · exact emptyCost461
    · exact serveCost461 a
  rw [hact, hold, sub_zero]

theorem feasible461 (a : ℕ) (ha : a = 1 ∨ a = 2) :
    (model par461).feasible data461 (policy461 a) := by
  change feasible data461 (policy461 a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s _
    exact True.intro
  · intro h
    change false = true at h
    contradiction
  · change {b : par461.Sample |
        ∀ k : ℕ, k ≤ finalIndex data461 b →
          good461 a (stage data461 (policy461 a) b k)
            (0 < k ∧ k < finalIndex data461 b)} ∈ ae data461.law
    apply Filter.mem_of_superset Filter.univ_mem
    intro b _ k hk
    exact stageGood461 a ha b k hk
  · haveI : IsProbabilityMeasure data461.law := probability461
    rw [cumulative461]
    exact integrable_const (0 : ℝ)

theorem value461 (a : ℕ) :
    (model par461).value data461 (policy461 a) = 0 := by
  change (∫ b, cumulative data461 (policy461 a) b ∂data461.law) = 0
  rw [cumulative461]
  simp

theorem reachable461 (a : ℕ) (ha : a = 1 ∨ a = 2) :
    PlanGraph.Reachable (model par461) data461 (policy461 a) 0 := by
  exact ⟨policy461 a, feasible461 a ha, rfl, value461 a⟩

-- 唯一厨师就是每笔订单的相容厨师，故省去 z 的单元素厨师下标。
-- U 是原式的当前时段集合，其外的 z 不受本片段限定。
-- u 和 j 分别是恢复序列的时段及订单。恢复出的厨师和时刻
-- 通过公开 Schedule.job 表示，与参考模型的计划接口相同。

def fragment461 (s : State par461) (x : Schedule par461) : Prop :=
  ∃ b : ℕ, (b = 0 ∨ b = 1) ∧
  ∃ U : Finset ℕ,
    (∀ t, t ∈ U ↔ b ≤ t ∧ s.now ≤ (t : ℝ) ∧
      (t : ℝ) ≤ data461.horizon) ∧
  ∃ z : Order par461 → ℕ → ℕ,
    (∀ i ∈ s.pending, ∀ t ∈ U, z i t = 0 ∨ z i t = 1) ∧
    (∀ i ∈ s.pending, (∑ t ∈ U, z i t) = 1) ∧
  ∃ m : ℕ, ∃ u : Fin m → ℕ, ∃ j : Fin m → Order par461,
    StrictMono u ∧
    (∀ t, (∃ n, u n = t) ↔
      t ∈ U ∧ 1 ≤ ∑ i ∈ s.pending, z i t) ∧
    (∀ n, (∑ i ∈ s.pending, z i (u n)) = 1 ∧
      j n ∈ s.pending ∧ z (j n) (u n) = 1 ∧
      x.job (j n) = some (0, u n))

theorem window461 (a b t : ℕ) (hb : b = 0 ∨ b = 1) :
    t ∈ ({2, 3} : Finset ℕ) ↔
      b ≤ t ∧ (last461 a).now ≤ (t : ℝ) ∧
        (t : ℝ) ≤ data461.horizon := by
  change t ∈ ({2, 3} : Finset ℕ) ↔
    b ≤ t ∧ (3 : ℝ) / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> rcases hb with rfl | rfl <;> norm_num
  · rintro ⟨_, hlo, hhi⟩
    have hreal : (1 : ℝ) < (t : ℝ) := by linarith
    have hlow : 1 < t := by exact_mod_cast hreal
    have hhigh : t ≤ 3 := by exact_mod_cast hhi
    omega

-- 从求和等式得到非零开工，再从恢复等式取得对应的公开工作安排。
-- 因而只要该片段成立，改变其他隐藏变量就不能保留第 1 期开工。

theorem restriction461 (a : ℕ) (x : Schedule par461)
    (h : fragment461 (last461 a) x) :
    ∃ t ∈ ({2, 3} : Finset ℕ), x.job order461 = some (0, t) := by
  rcases h with ⟨b, hb, U, hU, z, _, hone, m, u, j, _, htimes, hrec⟩
  have hsum : (∑ t ∈ U, z order461 t) = 1 :=
    hone order461 (by simp [last461])
  have hpos : ∃ t ∈ U, 1 ≤ z order461 t := by
    by_contra hn
    have hz : (∑ t ∈ U, z order461 t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hnot : ¬ 1 ≤ z order461 t := fun hzt => hn ⟨t, ht, hzt⟩
      omega
    omega
  obtain ⟨t, ht, hz⟩ := hpos
  have hselected : 1 ≤ ∑ i ∈ (last461 a).pending, z i t := by
    simpa [last461] using hz
  obtain ⟨n, hn⟩ := (htimes t).mpr ⟨ht, hselected⟩
  obtain ⟨_, hj, _, hjob⟩ := hrec n
  have hj' : j n = order461 := by simpa [last461] using hj
  rw [hj', hn] at hjob
  exact ⟨t, (window461 a b t hb).mpr ((hU t).mp ht), hjob⟩

theorem impossibleFirst461 :
    ¬ fragment461 (last461 1) (serve461 1) := by
  intro h
  obtain ⟨t, ht, hj⟩ := restriction461 1 (serve461 1) h
  have heq : t = 1 := ((job461 1 order461 0 t).mp hj).2.2
  subst t
  norm_num at ht

-- 对照见证表明该必要片段允许第 2 期开工。
-- 此处只验证所列片段，不把它宣称为原稿其余全部公式的形式化。

theorem possibleSecond461 :
    fragment461 (last461 2) (serve461 2) := by
  refine ⟨1, Or.inr rfl, {2, 3},
    fun t => window461 2 1 t (Or.inr rfl),
    fun _ t => if t = 2 then 1 else 0, ?_, ?_,
    1, fun _ => 2, fun _ => order461, ?_, ?_, ?_⟩
  · intro i _ t _
    by_cases ht : t = 2 <;> simp [ht]
  · intro i _
    norm_num [Finset.sum_insert]
  · intro n k hnk
    exact False.elim ((ne_of_lt hnk) (Subsingleton.elim _ _))
  · intro t
    constructor
    · rintro ⟨_, rfl⟩
      simp [last461]
    · rintro ⟨_, hz⟩
      by_cases ht : t = 2
      · exact ⟨0, ht.symm⟩
      · simp [last461, ht] at hz
  · intro n
    simp [last461, serve461]

-- 正概率单订单历史的末次决策。所用状态直接取自 WholeReference.stage。
-- 在本实例上，初始车辆空闲，两次转移前均没有已经出发的行程，
-- 因而 advance 的各项筛选和返站更新与原稿对应转移逐项一致。

def terminalClause461 (π : Plan par461) : Prop :=
  let s := stage data461 π true (finalIndex data461 true)
  fragment461 s (π s)

theorem terminalReduction461 (a : ℕ) :
    terminalClause461 (policy461 a) ↔
      fragment461 (last461 a) (serve461 a) := by
  change fragment461 (stage data461 (policy461 a) true 2)
    (policy461 a (stage data461 (policy461 a) true 2)) ↔ _
  rw [finalStep461, lastAction461]

-- 对提交模型只要求其每个可行提升在这条正概率历史的末次决策
-- 满足上述原式片段。没有限定提交模型的私有类型、目标值或其他约束。

def honors461
    (M : ModelJudge.Model (Input par461) (Plan par461) ℝ) : Prop :=
  ∀ r : M.Raw data461, M.feasible data461 r →
    terminalClause461 (M.observe data461 r)

theorem verified :
    (model par461).accepts data461 ∧
    (∀ b : par461.Sample, data461.law {b} = (2 : ℝ≥0∞)⁻¹) ∧
    (model par461).feasible data461 (policy461 1) ∧
    (model par461).value data461 (policy461 1) = 0 ∧
    PlanGraph.Reachable (model par461) data461 (policy461 1) 0 ∧
    PlanGraph.Reachable (model par461) data461 (policy461 2) 0 ∧
    terminalClause461 (policy461 2) ∧
    ∀ M : ModelJudge.Model (Input par461) (Plan par461) ℝ,
      honors461 M →
      (∀ v : ℝ, ¬ PlanGraph.Reachable M data461 (policy461 1) v) ∧
      ¬ PlanGraph.Equivalent (model par461) M := by
  refine ⟨accepts461, mass461, feasible461 1 (Or.inl rfl),
    value461 1, reachable461 1 (Or.inl rfl),
    reachable461 2 (Or.inr rfl),
    (terminalReduction461 2).mpr possibleSecond461, ?_⟩
  intro M hM
  have excluded : ∀ v : ℝ,
      ¬ PlanGraph.Reachable M data461 (policy461 1) v := by
    rintro v ⟨r, hr, ho, _⟩
    have hf := hM r hr
    rw [ho] at hf
    exact impossibleFirst461 ((terminalReduction461 1).mp hf)
  refine ⟨excluded, ?_⟩
  intro heq
  exact excluded 0 ((heq.2 data461 accepts461 (policy461 1) 0).mp
    (reachable461 1 (Or.inl rfl)))

end
#check _root_.verified
#print axioms verified
