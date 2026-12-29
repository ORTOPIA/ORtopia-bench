import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- TYPE: projection
-- IDS: in_sets, in_data, in_gear, def_E1, def_Esav, def_E2, def_Etak, def_E3, con_E, def_F3, obj
-- CLAIM: 对六列车、每段一档的合法实例族，证明零调整零交付计划的完整目标值投影。
-- 第 i 段牵引系数为 5/2，其余为零时，参考图的值唯一为 30150。
-- 若未定义的第零列处理后储能补为 u，则该计划的值唯一为 32400-9*u(i)。
-- 特别地，自由补值允许 32400，参考图排除该值；补为全体 250 则整个图等价。
-- LINK: 原式列车编号为 1 至 6，def_E1 同时写第零列处理前储能为 250
-- 和首列处理前储能等于第零列处理后储能。后者不在 def_E3 的声明域内。
-- 下文分别保留这两个边界位置，以参数描述缺失项的各种补全，不把其中任何一种
-- 冒充原式的推论。其余时刻、乘客、档位、交付、储能和目标逐项沿用参考定义。
-- 证明任意允许补值集合的完整图等价判据。所有区分实例均满足原稿输入条件。
-- 因全体 250 是一种可能补全，不存在对所有初始寄存器都成立的图不等价结论。

open WholeReference
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev p360Par : Parameter := ⟨5, fun _ => 1⟩

abbrev P360Register := Station → ℝ

def p360Init : P360Register := fun _ => 250

def p360Box (u : P360Register) : Prop :=
  ∀ s, 0 ≤ u s ∧ u s ≤ 500

theorem p360InitBox : p360Box p360Init := by
  intro s
  norm_num [p360Init]

-- 原稿输入域在参考接口中的表示，列车轴上的到达率和下车比例保持常数。
def p360Public (d : Input p360Par) : Prop :=
  (model p360Par).accepts d ∧
  (∀ s j, d.rate s j = d.rate s 0 ∧ d.fraction s j = d.fraction s 0) ∧
  (∀ s k, 0 ≤ d.lower s k) ∧
  ∀ s j, d.lower s ⟨0, Nat.zero_lt_one⟩ ≤
    if s = 4 then max 300 (d.running s j + d.runNoise s j - 30)
    else d.running s j + d.runNoise s j - 30

-- 按原稿的一基列车编号，第零列无法由原声明域中的任何前驱映射表示。
theorem p360NoPredecessor :
    ¬ ∃ f : Fin 6 → Fin 6,
      ∀ j, (f j).val + 1 = (j.val + 1) - 1 := by
  rintro ⟨f, h⟩
  have hz := h 0
  exact Nat.succ_ne_zero (f 0).val hz

-- u 表示缺失的 E3(s,0)，不是 E1(s,0)。
def p360Pre (u : P360Register) (x : State p360Par)
    (s : Station) (j : Fin 6) : ℝ :=
  previousTrain (x.energyAfter s) (u s) j

def p360E1 (u : P360Register) (x : State p360Par)
    (s : Station) : Fin 7 → ℝ :=
  Fin.cases 250 (p360Pre u x s)

def p360E3 (u : P360Register) (x : State p360Par)
    (s : Station) : Fin 7 → ℝ :=
  Fin.cases (u s) (x.energyAfter s)

theorem p360Boundary (u : P360Register) (x : State p360Par) (s : Station) :
    p360E1 u x s 0 = 250 ∧
    p360E3 u x s 0 = u s ∧
    p360E1 u x s 1 = u s ∧
    ∀ j : Fin 6, p360E1 u x s j.succ = p360E3 u x s j.castSucc := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro j
  induction j using Fin.cases with
  | zero => rfl
  | succ i =>
    have he : i.succ.castSucc = i.castSucc.succ := rfl
    simp [p360E1, p360E3, p360Pre, previousTrain, he]

-- 依次为 def_Esav、def_Etak、def_E3，参数 a 是本列处理前储能。
def p360Save (d : Input p360Par) (x : State p360Par)
    (s : Station) (j : Fin 6) (a : ℝ) : ℝ :=
  min (0.9 * max 0 (braking d x s j - sent x s j / 0.7)) (500 - a)

def p360Take (d : Input p360Par) (x : State p360Par)
    (s : Station) (j : Fin 6) (a : ℝ) : ℝ :=
  min (0.9 * (a + p360Save d x s j a))
    (max 0 (traction d x s j - received x s j))

def p360After (d : Input p360Par) (x : State p360Par)
    (s : Station) (j : Fin 6) (a : ℝ) : ℝ :=
  a + p360Save d x s j a - p360Take d x s j a / 0.9

def p360Slot (d : Input p360Par) (x : State p360Par)
    (s : Station) (j : Fin 6) (a b : ℝ) : Prop :=
  sent x s j ≤ 0.7 * braking d x s j ∧
  received x s j ≤ traction d x s j ∧
  b = p360After d x s j a ∧
  0 ≤ b ∧ b ≤ 500 ∧
  0 ≤ p360Save d x s j a ∧
  0 ≤ p360Take d x s j a ∧
  0 ≤ a + p360Save d x s j a ∧
  a + p360Save d x s j a ≤ 500 ∧
  0 ≤ auxiliary x s j

def p360Energy (u : P360Register) (d : Input p360Par)
    (x : State p360Par) : Prop :=
  (∀ s j k, 0 ≤ x.transfer s j k ∧
    x.transfer s j k ≤ (500 / 3600) * overlap d x s j k) ∧
  ∀ s j, p360Slot d x s j (p360Pre u x s j) (x.energyAfter s j)

def p360OK (u : P360Register) (d : Input p360Par)
    (x : State p360Par) : Prop :=
  timetable d x ∧ passengers d x ∧ p360Energy u d x

-- 四部分目标按位置和列车合并求和，运行调整项单独求和。
def p360Cell (u : P360Register) (d : Input p360Par)
    (x : State p360Par) (s : Station) (j : Fin 6) : ℝ :=
  0.8 * (depart d x s j - d.plannedDepart s j)^2 +
  (if j.val = 0 then 0 else (gap d x s j - 300)^2) +
  (1 / 2) * d.rate s j * (gap d x s j)^2 +
  1.5 * previousTrain (x.left s) 0 j * gap d x s j +
  10 * (traction d x s j + auxiliary x s j - received x s j -
    p360Take d x s j (p360Pre u x s j)) +
  0.5 * (x.dwellControl s j)^2

def p360Value (u : P360Register) (d : Input p360Par)
    (x : State p360Par) : ℝ :=
  (∑ s, ∑ j, p360Cell u d x s j) +
  0.5 * ∑ s, ∑ j, (x.runControl s j)^2

def p360At (u : P360Register) (d : Input p360Par)
    (plan : Plan p360Par) (v : ℝ) : Prop :=
  ∃ x : State p360Par,
    p360OK u d x ∧ x.toPlan = plan ∧ p360Value u d x = v

-- B 描述允许怎样补全缺失项。首列处理前的上下界来自 con_E。
def p360Model (B : P360Register → Prop) :
    ModelJudge.Model (Input p360Par) (Plan p360Par) (Value p360Par) where
  Raw := fun _ => P360Register × State p360Par
  accepts := p360Public
  feasible := fun d r => B r.1 ∧ p360Box r.1 ∧ p360OK r.1 d r.2
  observe := fun _ r => r.2.toPlan
  value := fun d r => p360Value r.1 d r.2
  sense := .min

theorem p360Projection (B : P360Register → Prop) (d : Input p360Par)
    (plan : Plan p360Par) (v : ℝ) :
    PlanGraph.Reachable (p360Model B) d plan v ↔
      ∃ u, B u ∧ p360Box u ∧ p360At u d plan v := by
  constructor
  · rintro ⟨⟨u, x⟩, ⟨hu, hb, hx⟩, hp, hv⟩
    exact ⟨u, hu, hb, x, hx, hp, hv⟩
  · rintro ⟨u, hu, hb, x, hx, hp, hv⟩
    exact ⟨(u, x), ⟨hu, hb, hx⟩, hp, hv⟩

-- 这里使用实际参考模型的定义相等性，没有引入替代参考图。
theorem p360ReferenceAt (d : Input p360Par) (plan : Plan p360Par) (v : ℝ) :
    PlanGraph.Reachable (model p360Par) d plan v ↔
      p360At p360Init d plan v := by
  rfl

theorem p360PreBounds {u : P360Register} {d : Input p360Par}
    {x : State p360Par} (hu : p360Box u) (hx : p360OK u d x)
    (s : Station) (j : Fin 6) :
    0 ≤ p360Pre u x s j ∧ p360Pre u x s j ≤ 500 := by
  induction j using Fin.cases with
  | zero => exact hu s
  | succ i =>
    have h := hx.2.2.2 s i.castSucc
    have hb : 0 ≤ x.energyAfter s i.castSucc ∧
        x.energyAfter s i.castSucc ≤ 500 := ⟨h.2.2.2.1, h.2.2.2.2.1⟩
    simpa [p360Pre, previousTrain] using hb

-- 非负交付量的有限和非负，且支配其中每一项。
theorem p360SumBounds (f : Fin 6 → ℝ) (hf : ∀ k, 0 ≤ f k)
    (t : Finset (Fin 6)) :
    0 ≤ ∑ k in t, f k ∧ ∀ k ∈ t, f k ≤ ∑ a in t, f a := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨add_nonneg (hf a) ih.1, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with he | hm
    · subst k
      exact le_add_of_nonneg_right ih.1
    · exact (ih.2 k hm).trans (le_add_of_nonneg_left (hf a))

-- 原稿不含位置零的交付变量。参考接口中的这一行只能补零。
theorem p360Padding {u : P360Register} {d : Input p360Par}
    {x : State p360Par} (hx : p360OK u d x) :
    (∀ j k, x.transfer 0 j k = 0) ∧
    (∀ j, sent x 0 j = 0) ∧
    (∀ j, received x 9 j = 0) := by
  have hz : ∀ j k, x.transfer 0 j k = 0 := by
    intro j k
    have h := (hx.2.2.2 0 j).1
    have hbr : braking d x 0 j = 0 := rfl
    rw [hbr, mul_zero] at h
    have hle : x.transfer 0 j k ≤ ∑ a, x.transfer 0 j a :=
      (p360SumBounds (x.transfer 0 j) (fun a => (hx.2.2.1 0 j a).1)
        Finset.univ).2 k (Finset.mem_univ k)
    exact le_antisymm (hle.trans h) (hx.2.2.1 0 j k).1
  refine ⟨hz, ?_, ?_⟩
  · intro j
    simp [sent, hz]
  · intro j
    have ho : opposite 9 = 0 := rfl
    simp [received, ho, hz]

theorem p360NonnegativeEnergy {u : P360Register} {d : Input p360Par}
    {x : State p360Par} (hx : p360OK u d x)
    (s : Station) (j : Fin 6) :
    0 ≤ traction d x s j ∧ 0 ≤ braking d x s j := by
  have hs : 0 ≤ sent x s j :=
    (p360SumBounds (x.transfer s j)
      (fun k => (hx.2.2.1 s j k).1) Finset.univ).1
  have hr : 0 ≤ received x s j :=
    (p360SumBounds (fun k => x.transfer (opposite s) k j)
      (fun k => (hx.2.2.1 (opposite s) k j).1) Finset.univ).1
  have hc := hx.2.2.2 s j
  refine ⟨hr.trans hc.2.1, ?_⟩
  by_contra h
  have hn : 0.7 * braking d x s j < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (lt_of_not_ge h)
  exact (not_lt_of_ge (hs.trans hc.1)) hn

-- 有限顺序上的前驱归纳，同时适用于车站轴与列车轴。
theorem p360Prior {n : ℕ} (P : Fin (n + 1) → Prop)
    (step : ∀ j, (∀ (f g : Fin (n + 1) → ℝ) (c : ℝ),
      (∀ k, P k → f k = g k) →
      previousTrain f c j = previousTrain g c j) → P j) :
    ∀ j, P j := by
  intro j
  induction j using Fin.induction with
  | zero =>
    exact step 0 (fun _ _ _ _ => rfl)
  | succ i ih =>
    apply step
    intro f g c h
    simpa [previousTrain] using h i.castSucc ih

-- 固定补值和公开计划后，所有私有状态唯一。
-- 此处同时处理乘客的两个前驱方向，排除仅比较某一次提升的错误。
theorem p360Unique (u : P360Register) (d : Input p360Par)
    (x y : State p360Par) (hx : p360OK u d x) (hy : p360OK u d y)
    (hp : x.toPlan = y.toPlan) : x = y := by
  rcases x with ⟨pl, a, n, m, b, k, e⟩
  rcases y with ⟨pl', a', n', m', b', k', e'⟩
  change pl = pl' at hp
  subst pl'
  have ha : a = a' := by
    funext s j
    induction s using Fin.induction with
    | zero =>
      exact (hx.1.1 j).trans (hy.1.1 j).symm
    | succ i ih =>
      have h1 := (hx.1.2.1 i j).1
      have h2 := (hy.1.2.1 i j).1
      exact h1.trans ((congrArg
        (fun w : ℝ =>
          w + (d.plannedDwell i.castSucc j + pl.dwellControl i.castSucc j +
            d.dwellNoise i.castSucc j) +
          (d.running i j + pl.runControl i j + d.runNoise i j)) ih).trans h2.symm)
  subst a'
  have hpass : ∀ s : Station, ∀ j : Fin 6,
      n s j = n' s j ∧ m s j = m' s j ∧ b s j = b' s j := by
    refine p360Prior (n := 9)
      (fun s => ∀ j : Fin 6,
        n s j = n' s j ∧ m s j = m' s j ∧ b s j = b' s j) ?_
    intro s ps
    refine p360Prior (n := 5)
      (fun j => n s j = n' s j ∧ m s j = m' s j ∧ b s j = b' s j) ?_
    intro j pj
    let X : State p360Par := ⟨pl, a, n, m, b, k, e⟩
    let Y : State p360Par := ⟨pl, a, n', m', b', k', e'⟩
    have hi : incoming X s j = incoming Y s j :=
      ps (fun t => n t j) (fun t => n' t j) 0
        (fun _ h => (h j).1)
    have hw : waitingBefore d X s j = waitingBefore d Y s j :=
      congrArg (fun w : ℝ => d.rate s j * gap d X s j + w)
        (pj (m s) (m' s) 0 (fun _ h => h.2.1))
    have cx := hx.2.1 s j
    have cy := hy.2.1 s j
    have hb : b s j = b' s j :=
      cx.1.trans ((congrArg₂
        (fun w r : ℝ => min w (1200 - r + d.fraction s j * r))
        hw hi).trans cy.1.symm)
    refine ⟨?_, ?_, hb⟩
    · exact cx.2.1.trans ((congrArg₂
        (fun r z : ℝ => r + z - d.fraction s j * r)
        hi hb).trans cy.2.1.symm)
    · exact cx.2.2.1.trans ((congrArg₂
        (fun w z : ℝ => w - z) hw hb).trans cy.2.2.1.symm)
  have hn : n = n' := funext fun s => funext fun j => (hpass s j).1
  have hm : m = m' := funext fun s => funext fun j => (hpass s j).2.1
  have hb : b = b' := funext fun s => funext fun j => (hpass s j).2.2
  subst n'
  subst m'
  subst b'
  have hk : k = k' := by
    funext i j
    exact @Subsingleton.elim (Fin 1) _ _ _
  subst k'
  have he : e = e' := by
    funext s
    apply funext
    refine p360Prior (n := 5) (fun j => e s j = e' s j) ?_
    intro j prev
    let X : State p360Par := ⟨pl, a, n, m, b, k, e⟩
    have hpre := prev (e s) (e' s) (u s) (fun _ h => h)
    have hnext := congrArg (p360After d X s j) hpre
    exact (hx.2.2.2 s j).2.2.1.trans
      (hnext.trans (hy.2.2.2 s j).2.2.1.symm)
  subst e'
  rfl

-- 第九位置无牵引需求。其初始补值可以独立改变，且不改变目标。
theorem p360ChargeBounds (d : Input p360Par) (x : State p360Par)
    (s : Station) (j : Fin 6) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 500) :
    0 ≤ p360Save d x s j a ∧
    0 ≤ a + p360Save d x s j a ∧
    a + p360Save d x s j a ≤ 500 := by
  have hn : 0 ≤ p360Save d x s j a :=
    le_min (mul_nonneg (by norm_num) (le_max_left _ _))
      (sub_nonneg.mpr ha.2)
  have hu : p360Save d x s j a ≤ 500 - a := min_le_right _ _
  exact ⟨hn, add_nonneg ha.1 hn, by linarith only [hu]⟩

def p360TerminalSeq (d : Input p360Par) (x : State p360Par)
    (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 =>
    if h : n < 6 then
      p360TerminalSeq d x a n +
        p360Save d x 9 ⟨n, h⟩ (p360TerminalSeq d x a n)
    else p360TerminalSeq d x a n

theorem p360TerminalBounds (d : Input p360Par) (x : State p360Par)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 500) (n : ℕ) :
    0 ≤ p360TerminalSeq d x a n ∧ p360TerminalSeq d x a n ≤ 500 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    by_cases hn : n < 6
    · rw [p360TerminalSeq, dif_pos hn]
      exact (p360ChargeBounds d x 9 ⟨n, hn⟩ _ ih).2
    · rw [p360TerminalSeq, dif_neg hn]
      exact ih

theorem p360TerminalTake {u : P360Register} {d : Input p360Par}
    {x : State p360Par} (hx : p360OK u d x)
    (j : Fin 6) (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 500) :
    p360Take d x 9 j a = 0 := by
  have htr : traction d x 9 j = 0 := rfl
  have hr : 0 ≤ received x 9 j :=
    (p360SumBounds (fun k => x.transfer (opposite 9) k j)
      (fun k => (hx.2.2.1 (opposite 9) k j).1) Finset.univ).1
  have hc := (p360ChargeBounds d x 9 j a ha).2.1
  unfold p360Take
  rw [htr, max_eq_left (sub_nonpos.mpr hr)]
  exact min_eq_right (mul_nonneg (by norm_num) hc)

theorem p360Transport {u w : P360Register}
    (hu : p360Box u) (hw : p360Box w)
    (hsame : ∀ i : SectionIdx, u i.castSucc = w i.castSucc)
    {d : Input p360Par} {plan : Plan p360Par} {v : ℝ} :
    p360At u d plan v → p360At w d plan v := by
  rintro ⟨x, hx, hp, hv⟩
  let y : State p360Par :=
    { x with
      energyAfter := fun s j =>
        if s = 9 then p360TerminalSeq d x (w 9) (j.val + 1)
        else x.energyAfter s j }
  have hother : ∀ s : Station, s ≠ 9 → ∀ j : Fin 6,
      p360Pre w y s j = p360Pre u x s j := by
    intro s hs j
    have hne : s.val ≠ 9 := fun h => hs (Fin.ext h)
    have hlt : s.val < 9 := by omega
    have he : u s = w s := hsame ⟨s.val, hlt⟩
    have hf : y.energyAfter s = x.energyAfter s := by
      funext k
      simp [y, hs]
    unfold p360Pre
    rw [hf, he]
  have hbefore : ∀ j : Fin 6,
      p360Pre w y 9 j = p360TerminalSeq d x (w 9) j.val := by
    intro j
    induction j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp [p360Pre, previousTrain, y]
  have hafter : ∀ j : Fin 6,
      y.energyAfter 9 j =
        p360TerminalSeq d x (w 9) j.val +
          p360Save d x 9 j (p360TerminalSeq d x (w 9) j.val) := by
    intro j
    change (if (9 : Station) = 9 then
      p360TerminalSeq d x (w 9) (j.val + 1) else x.energyAfter 9 j) = _
    rw [if_pos rfl, p360TerminalSeq, dif_pos j.isLt]
  have hy : p360OK w d y := by
    refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
    intro s j
    change p360Slot d x s j (p360Pre w y s j) (y.energyAfter s j)
    by_cases hs : s = 9
    · subst s
      rw [hbefore, hafter]
      have hb := p360TerminalBounds d x (w 9) (hw 9) j.val
      have hc := p360ChargeBounds d x 9 j _ hb
      have ht := p360TerminalTake hx j _ hb
      have old := hx.2.2.2 9 j
      refine ⟨old.1, old.2.1, ?_, hc.2.1, hc.2.2, hc.1,
        le_of_eq ht.symm, hc.2.1, hc.2.2, ?_⟩
      · unfold p360After
        rw [ht, zero_div, sub_zero]
      · exact old.2.2.2.2.2.2.2.2.2
    · have he : y.energyAfter s j = x.energyAfter s j := by
        simp [y, hs]
      rw [hother s hs j, he]
      exact hx.2.2.2 s j
  have ht : ∀ s j,
      p360Take d y s j (p360Pre w y s j) =
      p360Take d x s j (p360Pre u x s j) := by
    intro s j
    change p360Take d x s j (p360Pre w y s j) = _
    by_cases hs : s = 9
    · subst s
      exact (p360TerminalTake hx j _ (p360PreBounds hw hy 9 j)).trans
        (p360TerminalTake hx j _ (p360PreBounds hu hx 9 j)).symm
    · rw [hother s hs j]
  have hcell : ∀ s j, p360Cell w d y s j = p360Cell u d x s j := by
    intro s j
    unfold p360Cell
    rw [ht s j]
    rfl
  have hvalue : p360Value w d y = p360Value u d x := by
    unfold p360Value
    simp only [hcell]
  exact ⟨y, hy, hp, hvalue.trans hv⟩

-- 下面构造九组真实公开数据，每组仅一个运行段有牵引需求。
def p360Data (i : SectionIdx) : Input p360Par :=
  ⟨fun _ _ => 300,
   fun _ _ => 20,
   fun s j => 320 * s.val + 20 + 300 * j.val,
   fun _ _ => 0,
   fun _ _ => 0,
   fun _ _ => 0,
   fun _ _ => 0,
   fun j => 300 * j.val,
   fun s => 320 * s.val - 280,
   fun _ _ => 0,
   fun t _ => if t.castSucc = i.castSucc then 5 / 2 else 0,
   fun _ _ => 0,
   fun _ _ => 0,
   fun _ _ => 0⟩

def p360Plan : Plan p360Par :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩

def p360State (i : SectionIdx) (u : P360Register) : State p360Par :=
  ⟨p360Plan,
   fun s j => 320 * s.val + 300 * j.val,
   fun _ _ => 0,
   fun _ _ => 0,
   fun _ _ => 0,
   fun _ _ => ⟨0, Nat.zero_lt_one⟩,
   fun s _ => if s = i.castSucc then 0 else u s⟩

theorem p360Accepted (i : SectionIdx) :
    (model p360Par).accepts (p360Data i) := by
  refine ⟨?_, ?_⟩
  · intro s j
    norm_num [p360Data]
  · intro s
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · intro a b h
      have he : a = b := @Subsingleton.elim (Fin 1) _ _ _
      exact False.elim (h.ne he)
    · intro k
      refine ⟨?_, by norm_num [p360Data], by norm_num [p360Data],
        by norm_num [p360Data]⟩
      change (0 : ℝ) ≤ (if s.castSucc = i.castSucc then 5 / 2 else 0)
      split <;> norm_num

theorem p360Valid (i : SectionIdx) : p360Public (p360Data i) := by
  refine ⟨p360Accepted i, ?_, ?_, ?_⟩
  · intro s j
    exact ⟨rfl, rfl⟩
  · intro s k
    exact le_rfl
  · intro s j
    by_cases hs : s = 4 <;> norm_num [p360Data, hs, max_def]

theorem p360Depart (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    depart (p360Data i) (p360State i u) s j =
      (p360Data i).plannedDepart s j := by
  simp [depart, dwell, p360Data, p360State, p360Plan]
  ring

theorem p360Gap (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    gap (p360Data i) (p360State i u) s j = 300 := by
  induction j using Fin.cases with
  | zero =>
    norm_num [gap, previousTrain, depart, dwell, p360Data, p360State, p360Plan]
  | succ k =>
    norm_num [gap, previousTrain, depart, dwell, p360Data, p360State, p360Plan]
    ring

theorem p360Times (i : SectionIdx) (u : P360Register) :
    timetable (p360Data i) (p360State i u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    simp [p360Data, p360State]
  · intro s j
    refine ⟨?_, by norm_num [p360State, p360Plan],
      by norm_num [p360State, p360Plan],
      by norm_num [p360Data, p360State, p360Plan, run], ?_⟩
    · simp [depart, dwell, run, p360Data, p360State, p360Plan]
      ring
    · intro a _
      exact le_of_eq (@Subsingleton.elim (Fin 1) _ _ _)
  · intro j
    norm_num [run, p360Data, p360State, p360Plan]
  · intro s j
    refine ⟨by norm_num [p360State, p360Plan],
      by norm_num [p360State, p360Plan],
      by norm_num [dwell, p360Data, p360State, p360Plan], ?_⟩
    rw [p360Gap]
    split <;> norm_num

theorem p360People (i : SectionIdx) (u : P360Register) :
    passengers (p360Data i) (p360State i u) := by
  intro s j
  have hi : incoming (p360State i u) s j = 0 := by
    induction s using Fin.cases <;>
      simp [incoming, previousStation, p360State]
  have hw : waitingBefore (p360Data i) (p360State i u) s j = 0 := by
    induction j using Fin.cases <;>
      simp [waitingBefore, previousTrain, p360Data, p360State]
  simp only [alight, hi, hw]
  norm_num [p360Data, p360State, p360Plan, dwell, min_def]

theorem p360TestPre (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    p360Pre u (p360State i u) s j =
      if j.val = 0 then u s else if s = i.castSucc then 0 else u s := by
  induction j using Fin.cases <;>
    simp [p360Pre, previousTrain, p360State]

theorem p360TestBounds (i : SectionIdx) (u : P360Register) (hu : p360Box u)
    (s : Station) (j : Fin 6) :
    0 ≤ p360Pre u (p360State i u) s j ∧
    p360Pre u (p360State i u) s j ≤ 500 := by
  rw [p360TestPre]
  split
  · exact hu s
  · split
    · norm_num
    · exact hu s

theorem p360TestSent (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    sent (p360State i u) s j = 0 := by
  simp [sent, p360State, p360Plan]

theorem p360TestReceived (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    received (p360State i u) s j = 0 := by
  simp [received, p360State, p360Plan]

theorem p360TestBrake (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    braking (p360Data i) (p360State i u) s j = 0 := by
  induction s using Fin.cases <;>
    simp [braking, inbound, p360Data, p360State]

theorem p360TestTraction (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    traction (p360Data i) (p360State i u) s j =
      if s = i.castSucc then 500 else 0 := by
  by_cases hs : s.val < 9
  · rw [traction, outbound, dif_pos hs]
    change (200 + (0.075 : ℝ) * 0) *
      (if s = i.castSucc then (5 / 2 : ℝ) else 0) = _
    by_cases he : s = i.castSucc <;> norm_num [he]
  · have he : s ≠ i.castSucc := by
      intro h
      subst s
      exact hs i.isLt
    rw [traction, outbound, dif_neg hs, if_neg he]

theorem p360TestAux (i : SectionIdx) (u : P360Register)
    (s : Station) (j : Fin 6) :
    auxiliary (p360State i u) s j =
      if s = 0 then 0 else 40 / 9 := by
  induction s using Fin.cases with
  | zero => norm_num [auxiliary]
  | succ k =>
    have hne : k.succ ≠ (0 : Station) := by
      intro h
      have he := congrArg Fin.val h
      exact Nat.succ_ne_zero k.val he
    rw [if_neg hne]
    norm_num [auxiliary, p360State]
    ring

theorem p360TestSave (i : SectionIdx) (u : P360Register) (hu : p360Box u)
    (s : Station) (j : Fin 6) :
    p360Save (p360Data i) (p360State i u) s j
      (p360Pre u (p360State i u) s j) = 0 := by
  have hb := p360TestBounds i u hu s j
  unfold p360Save
  rw [p360TestBrake, p360TestSent, zero_div, sub_zero, max_self, mul_zero]
  exact min_eq_left (sub_nonneg.mpr hb.2)

theorem p360TestTake (i : SectionIdx) (u : P360Register) (hu : p360Box u)
    (s : Station) (j : Fin 6) :
    p360Take (p360Data i) (p360State i u) s j
      (p360Pre u (p360State i u) s j) =
    if s = i.castSucc then
      (if j.val = 0 then 0.9 * u i.castSucc else 0)
    else 0 := by
  have hb := p360TestBounds i u hu s j
  unfold p360Take
  rw [p360TestSave i u hu, add_zero, p360TestTraction,
    p360TestReceived, sub_zero]
  by_cases hs : s = i.castSucc
  · simp only [if_pos hs]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 500)]
    have hle : 0.9 * p360Pre u (p360State i u) s j ≤ 500 := by
      calc
        0.9 * p360Pre u (p360State i u) s j ≤ (0.9 : ℝ) * 500 :=
          mul_le_mul_of_nonneg_left hb.2 (by norm_num)
        _ ≤ 500 := by norm_num
    rw [min_eq_left hle, p360TestPre]
    by_cases hj : j.val = 0 <;> simp [hj, hs]
  · simp only [if_neg hs, max_self]
    exact min_eq_right (mul_nonneg (by norm_num) hb.1)

theorem p360TestEnergy (i : SectionIdx) (u : P360Register)
    (hu : p360Box u) :
    p360Energy u (p360Data i) (p360State i u) := by
  constructor
  · intro s j k
    exact ⟨le_rfl, mul_nonneg (by norm_num) (le_max_left _ _)⟩
  · intro s j
    have hb := p360TestBounds i u hu s j
    have hc := p360ChargeBounds (p360Data i) (p360State i u) s j _ hb
    have he : 0 ≤ (p360State i u).energyAfter s j ∧
        (p360State i u).energyAfter s j ≤ 500 := by
      change 0 ≤ (if s = i.castSucc then (0 : ℝ) else u s) ∧
        (if s = i.castSucc then (0 : ℝ) else u s) ≤ 500
      split
      · norm_num
      · exact hu s
    refine ⟨?_, ?_, ?_, he.1, he.2, hc.1, ?_, hc.2.1, hc.2.2, ?_⟩
    · rw [p360TestSent, p360TestBrake]
      norm_num
    · rw [p360TestReceived, p360TestTraction]
      split <;> norm_num
    · unfold p360After
      rw [p360TestTake i u hu, p360TestSave i u hu, p360TestPre]
      change (if s = i.castSucc then (0 : ℝ) else u s) = _
      by_cases hs : s = i.castSucc <;>
        by_cases hj : j.val = 0 <;>
        simp [hs, hj]
      ring
    · rw [p360TestTake i u hu]
      split
      · split
        · exact mul_nonneg (by norm_num) (hu i.castSucc).1
        · exact le_rfl
      · exact le_rfl
    · rw [p360TestAux]
      split <;> norm_num

theorem p360TestOK (i : SectionIdx) (u : P360Register) (hu : p360Box u) :
    p360OK u (p360Data i) (p360State i u) :=
  ⟨p360Times i u, p360People i u, p360TestEnergy i u hu⟩

theorem p360TestCell (i : SectionIdx) (u : P360Register) (hu : p360Box u)
    (s : Station) (j : Fin 6) :
    p360Cell u (p360Data i) (p360State i u) s j =
      10 * ((if s = i.castSucc then (500 : ℝ) else 0) +
        (if s = 0 then (0 : ℝ) else 40 / 9) -
        (if s = i.castSucc then
          (if j.val = 0 then 0.9 * u i.castSucc else 0) else 0)) := by
  have hm : previousTrain ((p360State i u).left s) 0 j = 0 := by
    induction j using Fin.cases <;> simp [previousTrain, p360State]
  have hr : (p360Data i).rate s j = 0 := rfl
  have hg : (p360State i u).dwellControl s j = 0 := rfl
  unfold p360Cell
  rw [p360Depart, p360Gap, hr, hm, p360TestTraction, p360TestAux,
    p360TestReceived, p360TestTake i u hu, hg]
  simp

theorem p360TestRow (i : SectionIdx) (u : P360Register) (hu : p360Box u)
    (s : Station) :
    (∑ j : Fin 6, p360Cell u (p360Data i) (p360State i u) s j) =
      (if s = i.castSucc then 30000 - 9 * u i.castSucc else 0) +
      (800 / 3 - (if s = 0 then (800 / 3 : ℝ) else 0)) := by
  rw [Fin.sum_univ_succ]
  simp only [p360TestCell i u hu]
  by_cases hs : s = i.castSucc
  · simp only [if_pos hs]
    by_cases hz : s = 0 <;> simp [hz, nsmul_eq_mul] <;> ring
  · simp only [if_neg hs]
    by_cases hz : s = 0
    · simp [hz]
    · simp [hz, nsmul_eq_mul]
      ring

theorem p360TestValue (i : SectionIdx) (u : P360Register)
    (hu : p360Box u) :
    p360Value u (p360Data i) (p360State i u) =
      32400 - 9 * u i.castSucc := by
  have hr : (∑ s, ∑ j, ((p360State i u).runControl s j)^2) = (0 : ℝ) := by
    simp [p360State, p360Plan]
  unfold p360Value
  simp only [p360TestRow i u hu, hr, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp [nsmul_eq_mul]
  ring

-- 精确投影，包括对所有其他可能私有提升的排除。
theorem p360TestAt (i : SectionIdx) (u : P360Register)
    (hu : p360Box u) (v : ℝ) :
    p360At u (p360Data i) p360Plan v ↔
      v = 32400 - 9 * u i.castSucc := by
  constructor
  · rintro ⟨x, hx, hp, hv⟩
    have he := p360Unique u (p360Data i) x (p360State i u)
      hx (p360TestOK i u hu) hp
    subst x
    exact hv.symm.trans (p360TestValue i u hu)
  · intro hv
    exact ⟨p360State i u, p360TestOK i u hu, rfl,
      (p360TestValue i u hu).trans hv.symm⟩

theorem p360ReferenceGraph (i : SectionIdx) (v : ℝ) :
    PlanGraph.Reachable (model p360Par) (p360Data i) p360Plan v ↔
      v = 30150 := by
  rw [p360ReferenceAt, p360TestAt i p360Init p360InitBox]
  norm_num [p360Init]

theorem p360CompletedGraph (B : P360Register → Prop)
    (i : SectionIdx) (v : ℝ) :
    PlanGraph.Reachable (p360Model B) (p360Data i) p360Plan v ↔
      ∃ u, B u ∧ p360Box u ∧ v = 32400 - 9 * u i.castSucc := by
  rw [p360Projection]
  constructor
  · rintro ⟨u, hu, hb, hx⟩
    exact ⟨u, hu, hb, (p360TestAt i u hb v).mp hx⟩
  · rintro ⟨u, hu, hb, hv⟩
    exact ⟨u, hu, hb, (p360TestAt i u hb v).mpr hv⟩

-- 对所有允许补值集合给出双向的完整图判据。
-- 必要性只用上述九个合法公开实例，充分性对参考接受的全部输入成立。
theorem p360Classification (B : P360Register → Prop) :
    PlanGraph.Equivalent (model p360Par) (p360Model B) ↔
      (∃ u, B u ∧ p360Box u) ∧
      (∀ u, B u → p360Box u → ∀ i : SectionIdx, u i.castSucc = 250) := by
  constructor
  · intro he
    have h0 := (he.2 (p360Data 0) (p360Accepted 0) p360Plan 30150).mp
      ((p360ReferenceGraph 0 30150).mpr rfl)
    obtain ⟨u, hu, hb, _⟩ := (p360CompletedGraph B 0 30150).mp h0
    refine ⟨⟨u, hu, hb⟩, ?_⟩
    intro w hw hbw i
    have hc : PlanGraph.Reachable (p360Model B) (p360Data i) p360Plan
        (32400 - 9 * w i.castSucc) :=
      (p360CompletedGraph B i _).mpr ⟨w, hw, hbw, rfl⟩
    have hr := (he.2 (p360Data i) (p360Accepted i) p360Plan _).mpr hc
    have hv := (p360ReferenceGraph i _).mp hr
    linarith only [hv]
  · rintro ⟨⟨u, hu, hb⟩, hall⟩
    refine ⟨rfl, ?_⟩
    intro d _ plan v
    rw [p360ReferenceAt, p360Projection]
    constructor
    · intro hx
      have hs : ∀ i : SectionIdx, p360Init i.castSucc = u i.castSucc :=
        fun i => (hall u hu hb i).symm
      exact ⟨u, hu, hb, p360Transport p360InitBox hb hs hx⟩
    · rintro ⟨w, hw, hbw, hx⟩
      have hs : ∀ i : SectionIdx, w i.castSucc = p360Init i.castSucc :=
        fun i => hall w hw hbw i
      exact p360Transport hbw p360InitBox hs hx

-- 不限候选模型的私有类型。只要每个可行提升确实满足这一完整补全，
-- 且该补全在所测运行段不能取 250，就不可能保留参考的计划和值。
theorem p360Necessary (i : SectionIdx)
    (M : ModelJudge.Model (Input p360Par) (Plan p360Par) (Value p360Par))
    (hM : ∀ r : M.Raw (p360Data i), M.feasible (p360Data i) r →
      ∃ (u : P360Register) (x : State p360Par),
        p360Box u ∧ u i.castSucc ≠ 250 ∧
        p360OK u (p360Data i) x ∧
        x.toPlan = M.observe (p360Data i) r ∧
        p360Value u (p360Data i) x = M.value (p360Data i) r) :
    ¬ PlanGraph.Equivalent (model p360Par) M := by
  intro he
  have hr := (p360ReferenceGraph i 30150).mpr rfl
  obtain ⟨r, hf, hp, hv⟩ :=
    (he.2 (p360Data i) (p360Accepted i) p360Plan 30150).mp hr
  obtain ⟨u, x, hb, hne, hx, hplan, hval⟩ := hM r hf
  have h := (p360TestAt i u hb 30150).mp
    ⟨x, hx, hplan.trans hp, hval.trans hv⟩
  apply hne
  linarith only [h]

theorem verified :
    (¬ ∃ f : Fin 6 → Fin 6, ∀ j, (f j).val + 1 = (j.val + 1) - 1) ∧
    (∀ i : SectionIdx,
      p360Public (p360Data i) ∧
      (model p360Par).accepts (p360Data i) ∧
      (model p360Par).feasible (p360Data i) (p360State i p360Init) ∧
      (model p360Par).value (p360Data i) (p360State i p360Init) = 30150 ∧
      (∀ v : ℝ,
        PlanGraph.Reachable (model p360Par) (p360Data i) p360Plan v ↔
          v = 30150) ∧
      (∀ (B : P360Register → Prop) (v : ℝ),
        PlanGraph.Reachable (p360Model B) (p360Data i) p360Plan v ↔
          ∃ u, B u ∧ p360Box u ∧ v = 32400 - 9 * u i.castSucc)) ∧
    (∀ B : P360Register → Prop,
      PlanGraph.Equivalent (model p360Par) (p360Model B) ↔
        (∃ u, B u ∧ p360Box u) ∧
        (∀ u, B u → p360Box u → ∀ i : SectionIdx, u i.castSucc = 250)) ∧
    PlanGraph.Reachable (p360Model (fun _ => True))
      (p360Data 0) p360Plan 32400 ∧
    (¬ PlanGraph.Reachable (model p360Par) (p360Data 0) p360Plan 32400) ∧
    (¬ PlanGraph.Equivalent (model p360Par) (p360Model (fun _ => True))) ∧
    PlanGraph.Equivalent (model p360Par) (p360Model (fun u => u = p360Init)) := by
  have hfree : PlanGraph.Reachable (p360Model (fun _ => True))
      (p360Data 0) p360Plan 32400 := by
    apply (p360CompletedGraph (fun _ => True) 0 32400).mpr
    refine ⟨fun _ => 0, trivial, ?_, ?_⟩
    · intro s
      norm_num
    · norm_num
  have hnot : ¬ PlanGraph.Reachable (model p360Par)
      (p360Data 0) p360Plan 32400 := by
    rw [p360ReferenceGraph]
    norm_num
  refine ⟨p360NoPredecessor, ?_, p360Classification, hfree, hnot, ?_, ?_⟩
  · intro i
    refine ⟨p360Valid i, p360Accepted i,
      p360TestOK i p360Init p360InitBox, ?_,
      p360ReferenceGraph i, fun B v => p360CompletedGraph B i v⟩
    change p360Value p360Init (p360Data i) (p360State i p360Init) = 30150
    rw [p360TestValue i p360Init p360InitBox]
    norm_num [p360Init]
  · intro he
    exact hnot ((he.2 (p360Data 0) (p360Accepted 0) p360Plan 32400).mpr hfree)
  · apply (p360Classification (fun u => u = p360Init)).mpr
    refine ⟨⟨p360Init, rfl, p360InitBox⟩, ?_⟩
    intro u hu _ i
    subst u
    rfl

end
#check _root_.verified
#print axioms verified
