import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: transfer
-- IDS: F01, F02, F03, F04, F05, F06, F07, F08, F09, F10, F11, F12
-- CLAIM: 对任意规模，若补全后的跨情景覆盖关系与参考一致，且允许衔接的费用
-- 可由同一个 c_rs 给出，则全部公开方案和精确目标值的图双向一致。
-- 另证两个具体障碍。单行程单路线单情景的合法公开数据中，F02 的两种域外
-- 补全分别允许价值零的选用方案和排除全部方案。两情景参考数据中，两个
-- 方案分别只在一个情景使用衔接，参考值为零和一，固定 c_rs 时二者必同值。
-- LINK: 按 B 和 K 的正式集合定义保留 F04，使用域外零延拓表达各项限定求和，
-- 显式保留 F11 的隐藏费用 g。F02 的补全作为参数，不指定原稿未给出的取值。
-- 第二例全部行程均相关，满足参考 accepts，但其情景衔接费不能来自公共的
-- 单一 c_rs。故该例仅证明在整个参考接口上坚持原 F11、F12 的条件性障碍，
-- 不把它宣称为双方共同费用数据上的反例。

open WholeReference
open scoped BigOperators

noncomputable section


set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {p : Parameter}

abbrev P15Table (n : Parameter) := S n → I n → R n → Bool
abbrev P15Price (n : Parameter) := R n → R n → ℝ

def p15Bit (b : Bool) : ℝ := if b then 1 else 0

def p15Y (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  d.relevant s i && d.belongs s i r

def p15A (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  d.relevant s i && d.insertable s i r

def p15Rw (d : Input p) (s : S p) (r : R p) : Bool :=
  decide (∃ i, p15Y d s i r = true)

def p15InsertUnion (d : Input p) (s : S p) (r : R p) : Bool :=
  decide (∃ i, p15A d s i r = true)

def p15B (d : Input p) (s : S p) (i : I p) (r : R p) : Bool :=
  p15InsertUnion d s r && p15Y d s i r && !d.nonscheduled s r

-- 仅在原稿未声明 R_iω 的位置读取补全表。
def p15Fill (d : Input p) (a : P15Table p) : P15Table p :=
  fun s i r => if d.relevant s i then d.belongs s i r else a s i r

theorem p15FillDeclared (d : Input p) (a : P15Table p)
    (s : S p) (i : I p) (r : R p) (h : d.relevant s i = true) :
    p15Fill d a s i r = d.belongs s i r := by
  simp [p15Fill, h]

def p15CoverageAgreement (d : Input p) (a : P15Table p) : Prop :=
  ∀ i r, d.allRoute r = true →
    ((∃ s, p15Fill d a s i r = true) ↔
      (∃ s, d.belongs s i r = true))

def p15PriceAgreement (d : Input p) (c : P15Price p) : Prop :=
  ∀ s r t, d.arc s r t = true → c r t = d.linkCost s r t

theorem p15AllRelevant (d : Input p) (a : P15Table p)
    (h : ∀ s i, d.relevant s i = true) :
    p15CoverageAgreement d a := by
  intro i r _
  simp [p15Fill, h]

theorem p15OwnCompletion (d : Input p) :
    p15CoverageAgreement d d.belongs := by
  intro i r _
  simp [p15Fill]

-- 公开布尔数组在各自的声明域外为零。
def p15Legal (d : Input p) (x : Plan p) : Prop :=
  (∀ s i r,
    (x.direct s i r = true → p15Y d s i r = true) ∧
    (x.inserted s i r = true → p15A d s i r = true) ∧
    (x.removed s i r = true → p15B d s i r = true)) ∧
  (∀ s r t, x.linked s r t = true → d.arc s r t = true)

-- 下列限制分别实现 H、E、K 和允许衔接上的求和。
def p15Mask (d : Input p) (x : Plan p) : Plan p where
  chosen := x.chosen
  direct := fun s i r => p15Y d s i r && x.direct s i r
  inserted := fun s i r => p15A d s i r && x.inserted s i r
  removed := fun s i r => p15B d s i r && x.removed s i r
  linked := fun s r t => d.arc s r t && x.linked s r t

theorem p15Keep (a b : Bool) (h : b = true → a = true) :
    (a && b) = b := by
  cases b with
  | false => simp
  | true => simp [h rfl]

theorem p15MaskEq (d : Input p) (x : Plan p) (h : p15Legal d x) :
    p15Mask d x = x := by
  have hy :
      (fun s i r => p15Y d s i r && x.direct s i r) = x.direct := by
    funext s i r
    exact p15Keep _ _ (h.1 s i r).1
  have ha :
      (fun s i r => p15A d s i r && x.inserted s i r) = x.inserted := by
    funext s i r
    exact p15Keep _ _ (h.1 s i r).2.1
  have hb :
      (fun s i r => p15B d s i r && x.removed s i r) = x.removed := by
    funext s i r
    exact p15Keep _ _ (h.1 s i r).2.2
  have hz :
      (fun s r t => d.arc s r t && x.linked s r t) = x.linked := by
    funext s r t
    exact p15Keep _ _ (h.2 s r t)
  unfold p15Mask
  rw [hy, ha, hb, hz]

-- F02 的并集遍历所有情景，参数 T 给出被读取的完整表。
def p15Cover (d : Input p) (T : P15Table p) (x : Plan p) : Prop :=
  ∀ r, d.allRoute r = true →
    (∑ i, if ∃ s, T s i r = true then p15Bit (x.chosen i) else 0) = 1

-- F05、F06、F07 的定义直接代入 F08、F09。
-- F10 保留原来的三个独立求和。
def p15Rules (d : Input p) (T : P15Table p) (x : Plan p) : Prop :=
  (∑ i, p15Bit (x.chosen i)) ≤ (d.routeLimit : ℝ) ∧
  p15Cover d T x ∧
  (∀ s r, d.nonscheduled s r = true →
    (∑ i, p15Bit (x.inserted s i r)) +
      (∑ i, p15Bit (x.direct s i r)) = 1) ∧
  (∀ s r, p15InsertUnion d s r = true → d.nonscheduled s r = false →
    (∑ i, p15Bit (x.inserted s i r)) =
      ∑ i, p15Bit (x.removed s i r)) ∧
  (∀ s r, p15Rw d s r = true →
    (∑ t, if p15Rw d s t then p15Bit (x.linked s r t) else 0) ≤
      (∑ i, p15Bit (x.direct s i r)) ∧
    (∑ t, if p15Rw d s t then p15Bit (x.linked s t r) else 0) ≤
      (∑ i, p15Bit (x.direct s i r))) ∧
  (∀ s i, d.relevant s i = true →
    (∑ r, if d.nonscheduled s r then 0 else p15Bit (x.direct s i r)) +
      (∑ r, p15Bit (x.inserted s i r)) +
      (∑ r, p15Bit (x.removed s i r)) ≤ p15Bit (x.chosen i))

theorem p15Split (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔
      p15Legal d x ∧ p15Rules d d.belongs x := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨⟨h₁, h₂⟩, h₃, h₄, h₅, h₆, h₇, ?_⟩
    intro s i hi
    have hh := h₈ s i hi
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hh
    exact hh
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅, h₆, h₇, h₈⟩
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_⟩
    intro s i hi
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact h₈ s i hi

theorem p15RulesAgreement (d : Input p) (a : P15Table p) (x : Plan p)
    (h : p15CoverageAgreement d a) :
    p15Rules d (p15Fill d a) x ↔ p15Rules d d.belongs x := by
  have he : ∀ r, d.allRoute r = true →
      (∑ i, if ∃ s, p15Fill d a s i r = true
        then p15Bit (x.chosen i) else 0) =
      (∑ i, if ∃ s, d.belongs s i r = true
        then p15Bit (x.chosen i) else 0) := by
    intro r hr
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : ∃ s, p15Fill d a s i r = true
    · rw [if_pos hi, if_pos ((h i r hr).mp hi)]
    · have hn : ¬ ∃ s, d.belongs s i r = true :=
        fun hu => hi ((h i r hr).mpr hu)
      rw [if_neg hi, if_neg hn]
  have hc : p15Cover d (p15Fill d a) x ↔ p15Cover d d.belongs x := by
    constructor
    · intro hu r hr
      exact (he r hr).symm.trans (hu r hr)
    · intro hu r hr
      exact (he r hr).trans (hu r hr)
  unfold p15Rules
  rw [hc]

-- F11 的五组费用。c 只有路线对两个下标。
def p15G (d : Input p) (c : P15Price p) (x : Plan p) (s : S p) : ℝ :=
  (∑ i, ∑ r, if d.nonscheduled s r then 0
    else (d.baseCost + d.runCost r - d.adjustment s i r) *
      p15Bit (x.direct s i r)) +
  (∑ i, ∑ r, if d.nonscheduled s r
    then (d.baseCost + d.runCost r) * p15Bit (x.direct s i r)
    else 0) +
  (∑ i, ∑ r, d.insertCost s i r * p15Bit (x.inserted s i r)) -
  (∑ i, ∑ r, d.adjustment s i r * p15Bit (x.removed s i r)) +
  (∑ r, ∑ t, (c r t - d.baseCost) * p15Bit (x.linked s r t))

-- F12
def p15Total (d : Input p) (x : Plan p) (g : S p → ℝ) : ℝ :=
  (∑ i, d.chooseCost i * p15Bit (x.chosen i)) +
    ∑ s, d.probability s * g s

theorem p15TotalEq (d : Input p) (c : P15Price p) (x : Plan p)
    (hs : p15Legal d x) (hc : p15PriceAgreement d c) :
    p15Total d x (p15G d c x) = (model p).value d x := by
  unfold p15Total
  change _ =
    (∑ i, d.chooseCost i * p15Bit (x.chosen i)) +
      ∑ s, d.probability s *
        ((∑ i, ∑ r,
          ((d.baseCost + d.runCost r) * p15Bit (x.direct s i r) -
            (if d.nonscheduled s r then 0
              else d.adjustment s i r * p15Bit (x.direct s i r)) +
            d.insertCost s i r * p15Bit (x.inserted s i r) -
            d.adjustment s i r * p15Bit (x.removed s i r))) +
          ∑ r, ∑ t, (d.linkCost s r t - d.baseCost) *
            p15Bit (x.linked s r t))
  refine congrArg
    (fun v : ℝ => (∑ i, d.chooseCost i * p15Bit (x.chosen i)) + v) ?_
  refine Finset.sum_congr rfl ?_
  intro s _
  refine congrArg (fun v : ℝ => d.probability s * v) ?_
  unfold p15G
  refine congrArg₂ (fun u v : ℝ => u + v) ?_ ?_
  · simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro r _
    cases d.nonscheduled s r <;> simp [sub_mul]
  · refine Finset.sum_congr rfl ?_
    intro r _
    refine Finset.sum_congr rfl ?_
    intro t _
    by_cases hz : x.linked s r t = true
    · rw [hc s r t (hs.2 s r t hz)]
    · simp [p15Bit, hz]

-- 原稿中 g 是隐藏变量，其定义作为可行性等式保留。
def p15Lift (d : Input p) (a : P15Table p) (c : P15Price p)
    (x : Plan p) (g : S p → ℝ) : Prop :=
  p15Legal d x ∧
  p15Rules d (p15Fill d a) (p15Mask d x) ∧
  ∀ s, g s = p15G d c (p15Mask d x) s

def p15Math (n : Parameter) (a : Input n → P15Table n)
    (c : Input n → P15Price n) :
    ModelJudge.Model (Input n) (Plan n) (Value n) where
  Raw := fun _ => Plan n × (S n → ℝ)
  accepts := fun d =>
    (∀ s, 0 ≤ d.probability s ∧ d.probability s ≤ 1) ∧
    (∑ s, d.probability s) = 1 ∧
    (∀ i, 0 ≤ d.chooseCost i)
  feasible := fun d w => p15Lift d (a d) (c d) w.1 w.2
  observe := fun _ w => w.1
  value := fun d w => p15Total d w.1 w.2
  sense := .min

theorem p15Project (a : Input p → P15Table p)
    (c : Input p → P15Price p) (d : Input p) (q : Plan p) (v : Value p) :
    PlanGraph.Reachable (p15Math p a c) d q v ↔
      p15Legal d q ∧
      p15Rules d (p15Fill d (a d)) q ∧
      p15Total d q (p15G d (c d) q) = v := by
  change (∃ w : Plan p × (S p → ℝ),
    p15Lift d (a d) (c d) w.1 w.2 ∧
    w.1 = q ∧ p15Total d w.1 w.2 = v) ↔ _
  constructor
  · rintro ⟨⟨x, g⟩, hw, hx, hv⟩
    change x = q at hx
    subst q
    change p15Lift d (a d) (c d) x g at hw
    change p15Total d x g = v at hv
    obtain ⟨hs, hr, hg⟩ := hw
    rw [p15MaskEq d x hs] at hr hg
    have hgg : g = p15G d (c d) x := funext hg
    rw [hgg] at hv
    exact ⟨hs, hr, hv⟩
  · rintro ⟨hs, hr, hv⟩
    refine ⟨(q, p15G d (c d) q), ?_, rfl, hv⟩
    change p15Lift d (a d) (c d) q (p15G d (c d) q)
    unfold p15Lift
    rw [p15MaskEq d q hs]
    exact ⟨hs, hr, fun _ => rfl⟩

-- 此传递不需要假设目标最优，也不需要给定某个特定的隐藏提升。
theorem p15Transfer (a : Input p → P15Table p)
    (c : Input p → P15Price p) (d : Input p)
    (ha : p15CoverageAgreement d (a d))
    (hc : p15PriceAgreement d (c d))
    (q : Plan p) (v : Value p) :
    PlanGraph.Reachable (model p) d q v ↔
      PlanGraph.Reachable (p15Math p a c) d q v := by
  rw [p15Project, p15RulesAgreement d (a d) q ha]
  constructor
  · rintro ⟨x, hx, hq, hv⟩
    change x = q at hq
    subst q
    obtain ⟨hs, hr⟩ := (p15Split d x).mp hx
    exact ⟨hs, hr, (p15TotalEq d (c d) x hs hc).trans hv⟩
  · rintro ⟨hs, hr, hv⟩
    exact ⟨q, (p15Split d q).mpr ⟨hs, hr⟩, rfl,
      (p15TotalEq d (c d) q hs hc).symm.trans hv⟩

-- 第一例。唯一情景没有相关行程，全部已声明的路线操作域均为空。
abbrev p15One : Parameter := ⟨1, 1, 1⟩

def p15Missing : Input p15One :=
  ⟨fun _ _ => false, fun _ _ _ => true,
    fun _ _ _ => false, fun _ _ => false,
    fun _ => true, fun _ _ _ => false,
    1, fun _ => 1, fun _ => 0, 0, fun _ => 0,
    fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩

def p15Pick : Plan p15One :=
  ⟨fun _ => true, fun _ _ _ => false, fun _ _ _ => false,
    fun _ _ _ => false, fun _ _ _ => false⟩

def p15FullTable : Input p15One → P15Table p15One :=
  fun _ _ _ _ => true

def p15EmptyTable : Input p15One → P15Table p15One :=
  fun _ _ _ _ => false

def p15ZeroPrice : Input p15One → P15Price p15One :=
  fun _ _ _ => 0

theorem p15MissingAccepted : (model p15One).accepts p15Missing := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  change (∑ _ : Fin 1, (1 : ℝ)) = 1
  simp

theorem p15MissingFeasible :
    (model p15One).feasible p15Missing p15Pick := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i r
    simp [p15Pick]
  · intro s r t h
    change false = true at h
    cases h
  · change (∑ _ : Fin 1, (1 : ℝ)) ≤ ((1 : ℕ) : ℝ)
    simp
  · intro r _
    change (∑ _ : Fin 1,
      if ∃ _ : Fin 1, true = true then (1 : ℝ) else 0) = 1
    simp
  · intro s r h
    change false = true at h
    cases h
  · intro s r h
    change decide (∃ _ : Fin 1, false = true) = true at h
    simp at h
  · intro s r h
    change decide (∃ _ : Fin 1, false = true) = true at h
    simp at h
  · intro s i h
    change false = true at h
    cases h

theorem p15MissingReach :
    PlanGraph.Reachable (model p15One) p15Missing p15Pick 0 := by
  have hs := ((p15Split p15Missing p15Pick).mp p15MissingFeasible).1
  have hc : p15PriceAgreement p15Missing (p15ZeroPrice p15Missing) :=
    fun _ _ _ _ => rfl
  refine ⟨p15Pick, p15MissingFeasible, rfl, ?_⟩
  rw [← p15TotalEq p15Missing (p15ZeroPrice p15Missing) p15Pick hs hc]
  simp [p15Total, p15G, p15Missing, p15ZeroPrice]

theorem p15FullReach :
    PlanGraph.Reachable (p15Math p15One p15FullTable p15ZeroPrice)
      p15Missing p15Pick 0 := by
  have ha : p15CoverageAgreement p15Missing (p15FullTable p15Missing) := by
    intro i r _
    simp [p15Fill, p15Missing, p15FullTable]
  have hc : p15PriceAgreement p15Missing (p15ZeroPrice p15Missing) :=
    fun _ _ _ _ => rfl
  exact (p15Transfer p15FullTable p15ZeroPrice p15Missing ha hc
    p15Pick 0).mp p15MissingReach

theorem p15EmptyImpossible (q : Plan p15One) (v : Value p15One) :
    ¬ PlanGraph.Reachable (p15Math p15One p15EmptyTable p15ZeroPrice)
      p15Missing q v := by
  intro h
  have hr := ((p15Project p15EmptyTable p15ZeroPrice
    p15Missing q v).mp h).2.1
  have hf := hr.2.1 0 rfl
  simp [p15Fill, p15Missing, p15EmptyTable] at hf

-- 第二例。两种情景等概率，唯一行程始终相关且包含唯一路线。
-- 基本费用、运行费用、调整费用和提前费用均为零。
-- 参考输入的同一允许衔接在两情景中的费用分别为零和二。
abbrev p15Two : Parameter := ⟨1, 1, 2⟩

def p15DifferentPrices : Input p15Two :=
  ⟨fun _ _ => true, fun _ _ _ => true,
    fun _ _ _ => false, fun _ _ => false,
    fun _ => true, fun _ _ _ => true,
    1, fun _ => (1 : ℝ) / 2, fun _ => 0,
    0, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
    fun s _ _ => if s = 0 then 0 else 2⟩

def p15Switch (b : Bool) : Plan p15Two :=
  ⟨fun _ => true, fun _ _ _ => true,
    fun _ _ _ => false, fun _ _ _ => false,
    fun s _ _ => if s = 0 then b else !b⟩

theorem p15DifferentAccepted :
    (model p15Two).accepts p15DifferentPrices := by
  constructor
  · intro s
    change (0 : ℝ) ≤ 1 / 2
    norm_num
  · change (∑ _ : Fin 2, (1 : ℝ) / 2) = 1
    norm_num [Fin.sum_univ_two]

theorem p15NoCommonPrice :
    ¬ ∃ c : P15Price p15Two, p15PriceAgreement p15DifferentPrices c := by
  rintro ⟨c, hc⟩
  have h₀ := hc 0 0 0 rfl
  have h₁ := hc 1 0 0 rfl
  have he := h₀.symm.trans h₁
  norm_num [p15DifferentPrices] at he

theorem p15LinkBound (u v : Bool) :
    (∑ _ : Fin 1, if u then p15Bit v else 0) ≤
      ∑ _ : Fin 1, (1 : ℝ) := by
  cases u <;> cases v <;> simp [p15Bit]

theorem p15SwitchFeasible (b : Bool) :
    (model p15Two).feasible p15DifferentPrices (p15Switch b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i r
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro h
      change false = true at h
      cases h
    · intro h
      change false = true at h
      cases h
  · exact fun _ _ _ _ => rfl
  · change (∑ _ : Fin 1, (1 : ℝ)) ≤ ((1 : ℕ) : ℝ)
    simp
  · intro r _
    change (∑ _ : Fin 1,
      if ∃ _ : Fin 2, true = true then (1 : ℝ) else 0) = 1
    simp
  · intro s r h
    change false = true at h
    cases h
  · intro s r h
    change decide (∃ _ : Fin 1, false = true) = true at h
    simp at h
  · intro s r _
    have hh := p15LinkBound (p15Rw p15DifferentPrices s r)
      (if s = 0 then b else !b)
    exact ⟨hh, hh⟩
  · intro s i _
    change (∑ _ : Fin 1, ((1 : ℝ) + 0 + 0)) ≤ 1
    simp

theorem p15SwitchValue (b : Bool) :
    (model p15Two).value p15DifferentPrices (p15Switch b) =
      (if b then (0 : ℝ) else 1) := by
  change (∑ _ : Fin 1, (0 : ℝ) * 1) +
    (∑ s : Fin 2, ((1 : ℝ) / 2) *
      ((∑ _i : Fin 1, ∑ _r : Fin 1,
        (((0 : ℝ) + 0) * 1 - 0 * 1 + 0 * 0 - 0 * 0)) +
        ∑ _r : Fin 1, ∑ _t : Fin 1,
          ((if s = 0 then (0 : ℝ) else 2) - 0) *
            p15Bit (if s = 0 then b else !b))) =
    (if b then (0 : ℝ) else 1)
  cases b <;> norm_num [Fin.sum_univ_two, p15Bit]

theorem p15SwitchReach (b : Bool) :
    PlanGraph.Reachable (model p15Two) p15DifferentPrices
      (p15Switch b) (if b then (0 : ℝ) else 1) := by
  exact ⟨p15Switch b, p15SwitchFeasible b, rfl, p15SwitchValue b⟩

-- 对每个固定的公共 c，直接计算原式 F11、F12 的精确结果。
theorem p15SharedValue (c : P15Price p15Two) (b : Bool) :
    p15Total p15DifferentPrices (p15Switch b)
      (p15G p15DifferentPrices c (p15Switch b)) =
        (1 : ℝ) / 2 * c 0 0 := by
  have twoSum (f : S p15Two → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  cases b <;>
    norm_num [p15Total, p15G, p15DifferentPrices, p15Switch, p15Bit,
      I, R, S, p15Two, Fin.sum_univ_two, twoSum]

-- 任意内部提升均须使用同一外部费用表。
-- 每个提升可以有不同的隐藏 g，但必须满足 F11 和 F12 的原始等式。
def p15CostFragment
    (m : ModelJudge.Model (Input p15Two) (Plan p15Two) (Value p15Two)) :
    Prop :=
  ∃ c : P15Price p15Two,
    ∀ w : m.Raw p15DifferentPrices, m.feasible p15DifferentPrices w →
      ∃ g : S p15Two → ℝ,
        (∀ s, g s = p15G p15DifferentPrices c
          (p15Mask p15DifferentPrices
            (m.observe p15DifferentPrices w)) s) ∧
        m.value p15DifferentPrices w =
          p15Total p15DifferentPrices (m.observe p15DifferentPrices w) g

theorem p15MathCostFragment (a : Input p15Two → P15Table p15Two)
    (c : Input p15Two → P15Price p15Two) :
    p15CostFragment (p15Math p15Two a c) := by
  refine ⟨c p15DifferentPrices, ?_⟩
  rintro ⟨x, g⟩ hw
  change p15Lift p15DifferentPrices (a p15DifferentPrices)
    (c p15DifferentPrices) x g at hw
  exact ⟨g, hw.2.2, rfl⟩

theorem p15ForcedValues
    (m : ModelJudge.Model (Input p15Two) (Plan p15Two) (Value p15Two))
    (h : p15CostFragment m) :
    ∃ k : ℝ, ∀ b : Bool, ∀ v : Value p15Two,
      PlanGraph.Reachable m p15DifferentPrices (p15Switch b) v → v = k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(1 : ℝ) / 2 * c 0 0, ?_⟩
  intro b v
  rintro ⟨w, hw, hp, hv⟩
  obtain ⟨g, hg, he⟩ := hc w hw
  rw [hp] at hg he
  have hs := ((p15Split p15DifferentPrices (p15Switch b)).mp
    (p15SwitchFeasible b)).1
  rw [p15MaskEq p15DifferentPrices (p15Switch b) hs] at hg
  have hgg : g = p15G p15DifferentPrices c (p15Switch b) := funext hg
  rw [hgg] at he
  exact hv.symm.trans (he.trans (p15SharedValue c b))

-- 这里的量词针对整个参考接受域上的扩展，不能将不同的情景价格
-- 当作原稿已合法给出的单一 c_rs。结论来自两个实际图点的值冲突。
theorem p15InterfaceObstruction
    (m : ModelJudge.Model (Input p15Two) (Plan p15Two) (Value p15Two))
    (h : p15CostFragment m) :
    ¬ PlanGraph.Equivalent (model p15Two) m := by
  intro he
  obtain ⟨k, hk⟩ := p15ForcedValues m h
  have h₀ : (0 : ℝ) = k :=
    hk true 0 ((he.2 p15DifferentPrices p15DifferentAccepted
      (p15Switch true) 0).mp (p15SwitchReach true))
  have h₁ : (1 : ℝ) = k :=
    hk false 1 ((he.2 p15DifferentPrices p15DifferentAccepted
      (p15Switch false) 1).mp (p15SwitchReach false))
  exact zero_ne_one (h₀.trans h₁.symm)

theorem verified :
    (∀ (n : Parameter) (a : Input n → P15Table n)
        (c : Input n → P15Price n) (d : Input n),
      p15CoverageAgreement d (a d) →
      p15PriceAgreement d (c d) →
      ∀ (q : Plan n) (v : Value n),
        PlanGraph.Reachable (model n) d q v ↔
        PlanGraph.Reachable (p15Math n a c) d q v) ∧
    ((model p15One).accepts p15Missing ∧
      (∀ s i r, p15Missing.relevant s i = true →
        p15Fill p15Missing (p15FullTable p15Missing) s i r =
        p15Fill p15Missing (p15EmptyTable p15Missing) s i r) ∧
      PlanGraph.Reachable (model p15One) p15Missing p15Pick 0 ∧
      PlanGraph.Reachable (p15Math p15One p15FullTable p15ZeroPrice)
        p15Missing p15Pick 0 ∧
      (∀ q v, ¬ PlanGraph.Reachable
        (p15Math p15One p15EmptyTable p15ZeroPrice) p15Missing q v)) ∧
    ((model p15Two).accepts p15DifferentPrices ∧
      (∀ s i, p15DifferentPrices.relevant s i = true) ∧
      (¬ ∃ c : P15Price p15Two, p15PriceAgreement p15DifferentPrices c) ∧
      PlanGraph.Reachable (model p15Two) p15DifferentPrices
        (p15Switch true) 0 ∧
      PlanGraph.Reachable (model p15Two) p15DifferentPrices
        (p15Switch false) 1 ∧
      (∀ m : ModelJudge.Model (Input p15Two) (Plan p15Two) (Value p15Two),
        p15CostFragment m → ¬ PlanGraph.Equivalent (model p15Two) m)) := by
  constructor
  · intro n a c d ha hc q v
    exact p15Transfer a c d ha hc q v
  constructor
  · refine ⟨p15MissingAccepted, ?_, p15MissingReach, p15FullReach,
      p15EmptyImpossible⟩
    intro s i r hi
    exact (p15FillDeclared p15Missing (p15FullTable p15Missing)
      s i r hi).trans
      (p15FillDeclared p15Missing (p15EmptyTable p15Missing)
        s i r hi).symm
  · exact ⟨p15DifferentAccepted, fun _ _ => rfl, p15NoCommonPrice,
      p15SwitchReach true, p15SwitchReach false, p15InterfaceObstruction⟩

end
#check _root_.verified
#print axioms verified
