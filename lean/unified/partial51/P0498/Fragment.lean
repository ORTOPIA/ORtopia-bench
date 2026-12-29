import WholeReference
import PlanGraph
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- TYPE: graph
-- IDS: f_obj, f_Jstar, f_piAdm, f_piDomain, f_piApply, f_pDomain, f_explore,
--      f_mean, f_phi, f_thetaStar, f_q, f_B, f_Q, f_Delta, f_Jalg
-- CLAIM: 原稿最大化收入，参考最小化遗憾，故所有保留原方向的模型均不等价。
-- 更强地，在一般特征分支取 T=5、T0=2、d=1、Dinf=1、零特征、零真参数、
-- 二点需求及 logistic 链接。证明参考接受、存在完整可行提升，且其遗憾至多为 1。
-- 原稿的同探索要求最优收入至少为 3/2，该公开报价方案本身的期望收入也至少为
-- 3/2，故即使不比较方向，两种收入记值方式均排除该参考联合图点。
-- LINK: 收入片段保留隐藏概率空间、需求过程及允许报价过程集合，并使用条件均值的
-- 有界测试函数等式、允许策略中的确定性后续报价及 f_obj 的上确界定义。
-- 对逐方案记值另保留隐藏种子映射以及公开报价函数与实际报价过程的对应等式。
-- 参考提升对任意满足所列条件的种子律、探索报价和两类扰动成立，因而也覆盖
-- 原稿的理想独立抽样。另给出种子点质量、探索价恒为 1/2 的无条件数值见证，
-- 其参考值为 1/2。该附加数值见证属于参考输入域，不满足原稿的均匀抽样要求。
-- 不将一般特征分支误作要求特征为 (1+x)/2 的标量特例，不修改原稿的目标单位。

open WholeReference MeasureTheory
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

abbrev cfg498 : Parameter := ⟨5, 1, Unit, 1⟩

def link498 (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

def cumul498 (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

def bound498 : ℝ := (1 + Real.exp 2) ^ 2 * Real.exp 2

theorem fraction498 {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have h₁ : a / b * (b * d) = a * d := by
    field_simp
    ring
  have h₂ : c / d * (b * d) = c * b := by
    field_simp
    ring
  constructor
  · intro h
    have he := mul_le_mul_of_nonneg_right h (mul_pos hb hd).le
    rwa [h₁, h₂] at he
  · intro h
    apply le_of_mul_le_mul_right _ (mul_pos hb hd)
    rwa [h₁, h₂]

theorem linkRange498 (z : ℝ) : P0498.priceOK (link498 z) := by
  constructor
  · unfold link498
    positivity
  · have h : Real.exp z / (1 + Real.exp z) ≤ (1 : ℝ) / 1 := by
      apply (fraction498 (by positivity) (by norm_num)).2
      linarith
    simpa [link498] using h

theorem linkStrict498 : StrictMono link498 := by
  intro x y hxy
  have he := Real.exp_lt_exp.mpr hxy
  by_contra h
  have hle : Real.exp y / (1 + Real.exp y) ≤
      Real.exp x / (1 + Real.exp x) := le_of_not_gt h
  have hc := (fraction498 (by positivity : 0 < 1 + Real.exp y)
    (by positivity : 0 < 1 + Real.exp x)).1 hle
  nlinarith

theorem cumulDeriv498 (z : ℝ) : HasDerivAt cumul498 (link498 z) z := by
  have h : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_add 1
  exact h.log (by positivity : 1 + Real.exp z ≠ 0)

theorem linkDeriv498 (z : ℝ) :
    HasDerivAt link498 (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have h : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).const_add 1
  have he := (Real.hasDerivAt_exp z).div h
    (by positivity : 1 + Real.exp z ≠ 0)
  have hnum : Real.exp z * (1 + Real.exp z) - Real.exp z * Real.exp z =
      Real.exp z := by ring
  change HasDerivAt link498
    ((Real.exp z * (1 + Real.exp z) - Real.exp z * Real.exp z) /
      (1 + Real.exp z) ^ 2) z at he
  rwa [hnum] at he

theorem linkContinuous498 : Continuous (deriv link498) := by
  have he : deriv link498 =
      fun z : ℝ => Real.exp z / (1 + Real.exp z) ^ 2 :=
    funext fun z => (linkDeriv498 z).deriv
  rw [he]
  exact Real.continuous_exp.div
    ((continuous_const.add Real.continuous_exp).pow 2)
    (fun z => by positivity)

theorem boundGe498 : 1 ≤ bound498 := by
  have he : 1 ≤ Real.exp 2 := by
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hs : 1 ≤ (1 + Real.exp 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.exp 2)]
  unfold bound498
  calc
    (1 : ℝ) = 1 * 1 := by norm_num
    _ ≤ (1 + Real.exp 2) ^ 2 * Real.exp 2 :=
      mul_le_mul hs he zero_le_one (sq_nonneg _)

theorem linkBounds498 (z : ℝ) (hz : |z| ≤ 2) :
    1 / bound498 ≤ deriv link498 z ∧ deriv link498 z ≤ bound498 := by
  rw [(linkDeriv498 z).deriv]
  have hz' := abs_le.mp hz
  have he := Real.exp_le_exp.mpr hz'.2
  have hp : 1 ≤ Real.exp 2 * Real.exp z := by
    rw [← Real.exp_add]
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 + z) := Real.exp_le_exp.mpr (by linarith [hz'.1])
  have hk : 0 < bound498 := lt_of_lt_of_le zero_lt_one boundGe498
  constructor
  · apply (fraction498 hk (by positivity)).2
    calc
      1 * (1 + Real.exp z) ^ 2 ≤ (1 + Real.exp 2) ^ 2 * 1 := by
        have hn := mul_nonneg (sub_nonneg.mpr he)
          (show 0 ≤ 2 + Real.exp 2 + Real.exp z by positivity)
        nlinarith
      _ ≤ (1 + Real.exp 2) ^ 2 * (Real.exp 2 * Real.exp z) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = Real.exp z * bound498 := by
        unfold bound498
        ring
  · apply le_trans _ boundGe498
    have h : Real.exp z / (1 + Real.exp z) ^ 2 ≤ (1 : ℝ) / 1 := by
      apply (fraction498 (by positivity) (by norm_num)).2
      nlinarith [Real.exp_pos z, sq_nonneg (Real.exp z)]
    simpa using h

def coin498 : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (0 : ℝ) +
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1 : ℝ)

theorem coinProb498 : IsProbabilityMeasure coin498 := by
  constructor
  rw [coin498, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem coinSupport498 :
    ∀ᵐ y ∂coin498, y ∈ ({0, 1} : Set ℝ) := by
  simp [ae_iff, coin498, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator]

structure Draws498 where
  law : Measure Seed
  probability : IsProbabilityMeasure law
  u : Seed → Time cfg498 → ℝ
  measurableU : ∀ t, Measurable (fun w => u w t)
  validU : ∀ w t, P0498.priceOK (u w t)
  tree : Seed → Time cfg498 → Mat cfg498
  fit : Seed → Fin cfg498.cap → Vec cfg498

def data498 (r : Draws498) : Input cfg498 where
  context := fun _ => ()
  phi := fun _ _ _ => 0
  thetaStar := fun _ => 0
  zeta := 1
  m := cumul498
  h := fun _ => cumul498 0
  f := link498
  base := coin498
  support := {0, 1}
  boundY := 1
  K := bound498
  G := 1
  explore := 2
  rho := 1
  gamma := 1
  eps1 := 1
  delta1 := 1 / 4
  eps2 := 1
  delta2 := 1 / 4
  firstRelease := none
  seedLaw := r.law
  uniform := r.u
  treeNoise := r.tree
  fitNoise := r.fit

theorem accepted498 (r : Draws498) : dataOK (data498 r) := by
  letI : IsProbabilityMeasure coin498 := coinProb498
  letI : IsProbabilityMeasure r.law := r.probability
  refine ⟨by decide, by decide, (by decide : (2 : ℕ) ≤ 5), ?_, ?_,
    zero_le_one, ?_, (inferInstance : SigmaFinite coin498), ?_, coinSupport498,
    boundGe498, le_rfl, ?_, le_rfl, linkStrict498, linkContinuous498, ?_,
    le_rfl, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_,
    (measure_univ : r.law Set.univ = 1), ?_⟩
  · intro h
    exact False.elim ((by decide : (2 : ℕ) ≠ 0) h)
  · simp [P0498.featureBounds, design, data498, P0498.normSq, cfg498]
  · intro y hy
    change y ∈ ({0, 1} : Set ℝ) at hy
    change |y| ≤ (1 : ℝ)
    rcases Set.mem_insert_iff.mp hy with h | h
    · rw [h]
      norm_num
    · rw [Set.mem_singleton_iff.mp h]
      norm_num
  · exact ((Set.finite_singleton (1 : ℝ)).insert 0).measurableSet
  · change (1 : ℝ) / 1 ≤ 1
    norm_num
  · intro z
    exact ⟨linkRange498 z, cumulDeriv498 z,
      (linkDeriv498 z).differentiableAt, linkBounds498 z⟩
  · change (0 : ℝ) < 1 / 4
    norm_num
  · change (0 : ℝ) < 1 / 4
    norm_num
  · filter_upwards with w
    exact r.validU w

theorem zeroIndex498 (r : Draws498) (x : Contexts cfg498)
    (t : Time cfg498) (q : ℝ) (b : Vec cfg498) :
    P0498.linearIndex (design (data498 r) x).toDesign t q b = 0 := by
  simp [P0498.linearIndex, P0498.feature, design, data498]

theorem meanHalf498 (r : Draws498) (t : Time cfg498) (q : ℝ) :
    mean (data498 r) t q = 1 / 2 := by
  unfold mean P0498.conditionalMean P0498.trueIndex
  rw [zeroIndex498]
  change link498 0 = 1 / 2
  norm_num [link498]

theorem likelihoodOne498 (r : Draws498) (x : Contexts cfg498)
    (t : Time cfg498) (q y : ℝ) (b : Vec cfg498) :
    P0498.likelihood (design (data498 r) x).toDesign
      (family (data498 r)) t q y b = 1 := by
  simp [P0498.likelihood, P0498.linearIndex, P0498.feature,
    design, family, data498]

theorem densityOne498 (r : Draws498) (a y : Series cfg498) :
    density (data498 r) a y = 1 := by
  unfold density
  apply Finset.prod_eq_one
  intro t _
  exact likelihoodOne498 r (data498 r).context t
    (a t) (y t) (data498 r).thetaStar

theorem sumFive498 (g : Time cfg498 → ℝ) :
    (∑ t, g t) = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
  change (∑ t : Fin 5, g t) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

theorem sumOne498 (g : Fin cfg498.dim → ℝ) :
    (∑ i, g i) = g 0 := by
  exact Fin.sum_univ_one g

theorem normOne498 (b : Vec cfg498) :
    P0498.normSq b = (b 0) ^ 2 := by
  exact sumOne498 (fun i => (b i) ^ 2)

theorem oracleValue498 (r : Draws498) : oracle (data498 r) = 5 / 2 := by
  unfold oracle
  calc
    (∑ t : Time cfg498, sSup {v : ℝ | ∃ a : ℝ, P0498.priceOK a ∧
        v = a * mean (data498 r) t a}) =
        ∑ _t : Time cfg498, (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro t _
      apply IsGreatest.csSup_eq
      constructor
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [meanHalf498, one_mul]⟩
      · rintro v ⟨a, ha, rfl⟩
        rw [meanHalf498]
        linarith [ha.2]
    _ = 5 / 2 := by
      rw [sumFive498]
      norm_num

def posted498 (r : Draws498) (w : Seed) : Series cfg498 :=
  fun t => if t.val < 2 then r.u w t else 1

def plan498 (r : Draws498) : Plan cfg498 :=
  ⟨fun _ _ w => posted498 r w⟩

theorem postOK498 (r : Draws498) (w : Seed) (t : Time cfg498) :
    P0498.priceOK (posted498 r w t) := by
  unfold posted498
  split
  · exact r.validU w t
  · exact ⟨zero_le_one, le_rfl⟩

theorem measurablePost498 (r : Draws498) : Measurable (posted498 r) := by
  apply measurable_pi_lambda
  intro t
  by_cases h : t.val < 2
  · simp only [posted498, if_pos h]
    exact r.measurableU t
  · simp only [posted498, if_neg h]
    exact measurable_const

-- 零特征下所有历史似然项均为 1，保留原参考中的正则项与拟合扰动。
theorem lossFormula498 (r : Draws498) (x : Contexts cfg498)
    (a y : Series cfg498) (w : Seed) (t : Time cfg498)
    (c : Fin cfg498.cap) (b : Vec cfg498) :
    loss (data498 r) x a y w t c b =
      max (data498 r).rho
        (2 * (data498 r).K * (data498 r).G / fitEps (data498 r)) /
        2 * (b 0) ^ 2 +
      fitSD (data498 r) * (data498 r).fitNoise w c 0 * b 0 := by
  have hz :
      (∑ j : Time cfg498, if j.val < t.val then
        -Real.log (P0498.likelihood (design (data498 r) x).toDesign
          (family (data498 r)) j (a j) (y j) b) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [likelihoodOne498]
    simp
  have hb :
      (∑ i : Fin cfg498.dim,
        fitSD (data498 r) * (data498 r).fitNoise w c i * b i) =
        fitSD (data498 r) * (data498 r).fitNoise w c 0 * b 0 :=
    sumOne498 (fun i =>
      fitSD (data498 r) * (data498 r).fitNoise w c i * b i)
  unfold loss
  rw [hz, zero_add, normOne498, hb]

theorem lossMinimum498 (r : Draws498) (x : Contexts cfg498)
    (a y : Series cfg498) (w : Seed) (t : Time cfg498) (c : Fin cfg498.cap) :
    ∃ b : Vec cfg498, P0498.normSq b ≤ 4 ∧
      ∀ v : Vec cfg498, P0498.normSq v ≤ 4 →
        loss (data498 r) x a y w t c b ≤ loss (data498 r) x a y w t c v := by
  let L : ℝ → ℝ := fun u => loss (data498 r) x a y w t c (fun _ => u)
  let k : ℝ := max (data498 r).rho
    (2 * (data498 r).K * (data498 r).G / fitEps (data498 r)) / 2
  let e : ℝ := fitSD (data498 r) * (data498 r).fitNoise w c 0
  have heq : L = fun u : ℝ => k * u ^ 2 + e * u := by
    funext u
    exact lossFormula498 r x a y w t c (fun _ => u)
  have hc : Continuous L := by
    rw [heq]
    have hk : Continuous (fun _ : ℝ => k) := continuous_const
    have he : Continuous (fun _ : ℝ => e) := continuous_const
    exact (hk.mul (continuous_id.pow 2)).add (he.mul continuous_id)
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hc.continuousOn
  refine ⟨fun _ => u, ?_, ?_⟩
  · rw [normOne498]
    have hp := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
    nlinarith
  · intro b hb
    rw [normOne498] at hb
    have hm : b 0 ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · nlinarith [sq_nonneg (b 0 + 2)]
      · nlinarith [sq_nonneg (b 0 - 2)]
    have hv : L u ≤ L (b 0) := hmin hm
    have he : (fun _ : Fin cfg498.dim => b 0) = b := by
      funext i
      exact congrArg b (Subsingleton.elim 0 i)
    change loss (data498 r) x a y w t c (fun _ => u) ≤
      loss (data498 r) x a y w t c (fun _ => b 0) at hv
    rwa [he] at hv

abbrev GoodState498 := {s : State cfg498 // 0 < s.cache.det}

def update498 (r : Draws498) (x : Contexts cfg498)
    (a y : Series cfg498) (w : Seed) (t : Time cfg498)
    (A : Mat cfg498) (o n : State cfg498) : Prop :=
  if fire : 2 * o.cache.det < A.det ∧ o.calls < cfg498.cap then
    n.cache = A ∧ n.calls = o.calls + 1 ∧
    P0498.normSq n.estimate ≤ 4 ∧
    ∀ b : Vec cfg498, P0498.normSq b ≤ 4 →
      loss (data498 r) x a y w t ⟨o.calls, fire.2⟩ n.estimate ≤
      loss (data498 r) x a y w t ⟨o.calls, fire.2⟩ b
  else n = o

theorem updateExists498 (r : Draws498) (x : Contexts cfg498)
    (a y : Series cfg498) (w : Seed) (t : Time cfg498)
    (A : Mat cfg498) (o : GoodState498) :
    ∃ n : GoodState498, update498 r x a y w t A o.val n.val := by
  by_cases h : 2 * o.val.cache.det < A.det ∧ o.val.calls < cfg498.cap
  · obtain ⟨b, hb, hm⟩ :=
      lossMinimum498 r x a y w t ⟨o.val.calls, h.2⟩
    have hp : 0 < A.det := by linarith [o.property, h.1]
    refine ⟨⟨⟨A, b, o.val.calls + 1⟩, hp⟩, ?_⟩
    unfold update498
    rw [dif_pos h]
    exact ⟨rfl, rfl, hb, hm⟩
  · refine ⟨o, ?_⟩
    unfold update498
    rw [dif_neg h]

theorem scoreTop498 (r : Draws498) (s : State cfg498)
    (v : Vec cfg498) (q : ℝ) (hq : P0498.priceOK q) :
    score (data498 r) s v q ≤ score (data498 r) s v 1 := by
  unfold score
  apply min_le_min le_rfl
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right hq.2 (linkRange498 _).1

theorem historyExists498 (r : Draws498) (x : Contexts cfg498)
    (y : Series cfg498) (w : Seed) :
    ∃ s : Time cfg498 → State cfg498, ∀ t : Time cfg498,
      transition (data498 r) x y (posted498 r w) w s t := by
  let d := data498 r
  let a := posted498 r w
  let A : Time cfg498 → Mat cfg498 := fun t =>
    (if t.val = 0 then d.firstRelease.getD 0 else release d x a w t.val) +
      (initial d).cache
  have hi : 0 < (initial d).cache.det := by
    simp [d, initial, data498]
  let start : GoodState498 := ⟨initial d, hi⟩
  have hstep (t : Time cfg498) (o : GoodState498) :
      ∃ n : GoodState498,
        if t.val < d.explore then n.val = o.val
        else update498 r x a y w t (A t) o.val n.val := by
    by_cases he : t.val < d.explore
    · exact ⟨o, by rw [if_pos he]⟩
    · obtain ⟨n, hn⟩ := updateExists498 r x a y w t (A t) o
      exact ⟨n, by rwa [if_neg he]⟩
  -- 第零期明确读取初始状态，其余各期读取递推所得的上一期状态。
  let prior498 : Time cfg498 → GoodState498 → GoodState498 :=
    fun t o => if 0 < t.val then o else start
  let go : Time cfg498 → GoodState498 → GoodState498 :=
    fun t o => Classical.choose (hstep t (prior498 t o))
  let chain : ℕ → GoodState498 :=
    Nat.rec (motive := fun _ => GoodState498) start
      (fun i o => if h : i < cfg498.periods then go ⟨i, h⟩ o else o)
  let s : Time cfg498 → State cfg498 := fun t => (chain (t.val + 1)).val
  refine ⟨s, ?_⟩
  intro t
  have hn : chain (t.val + 1) = go t (chain t.val) := by
    change (if h : t.val < cfg498.periods then
      go ⟨t.val, h⟩ (chain t.val) else chain t.val) = _
    rw [dif_pos t.isLt]
  have ho :
      (if 0 < t.val then
        s ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
       else initial d) = (prior498 t (chain t.val)).val := by
    by_cases ht : 0 < t.val
    · simp only [prior498, if_pos ht]
      change (chain (t.val - 1 + 1)).val = (chain t.val).val
      rw [Nat.sub_add_cancel ht]
    · simp only [prior498, if_neg ht, start]
  have hs :
      if t.val < d.explore then s t = (prior498 t (chain t.val)).val
      else update498 r x a y w t (A t)
        (prior498 t (chain t.val)).val (s t) := by
    have he : s t = (go t (chain t.val)).val := congrArg Subtype.val hn
    rw [he]
    exact Classical.choose_spec (hstep t (prior498 t (chain t.val)))
  rw [← ho] at hs
  change transition d x y a w s t
  by_cases he : t.val < d.explore
  · rw [if_pos he] at hs
    simp only [transition, if_pos he]
    refine ⟨hs, ?_⟩
    change (if t.val < 2 then r.u w t else 1) = r.u w t
    exact if_pos he
  · rw [if_neg he] at hs
    simp only [transition, if_neg he]
    refine ⟨hs, ne_of_gt (chain (t.val + 1)).property, ?_⟩
    intro q hq
    have ha : a t = 1 := if_neg he
    rw [ha]
    exact scoreTop498 r (s t) _ q hq

def raw498 (r : Draws498) : Raw cfg498 where
  plan := plan498 r
  state := fun x y w => Classical.choose (historyExists498 r x y w)

def remainder498 (r : Draws498) (w : Seed) : ℝ :=
  1 - r.u w 0 * (1 / 2) - r.u w 1 * (1 / 2)

theorem remainderBounds498 (r : Draws498) (w : Seed) :
    0 ≤ remainder498 r w ∧ remainder498 r w ≤ 1 := by
  unfold remainder498
  constructor
  · linarith [(r.validU w 0).2, (r.validU w 1).2]
  · linarith [(r.validU w 0).1, (r.validU w 1).1]

theorem integrandValue498 (r : Draws498) (w : Seed) (y : Series cfg498) :
    integrand (data498 r) (plan498 r) w y = remainder498 r w := by
  change density (data498 r) (posted498 r w) y *
      (oracle (data498 r) - predicted (data498 r) (posted498 r w)) = _
  rw [densityOne498, one_mul, oracleValue498, predicted, sumFive498]
  simp only [meanHalf498]
  change (5 : ℝ) / 2 -
    (r.u w 0 * (1 / 2) + (r.u w 1 * (1 / 2) +
      (1 * (1 / 2) + (1 * (1 / 2) + 1 * (1 / 2))))) =
    1 - r.u w 0 * (1 / 2) - r.u w 1 * (1 / 2)
  ring

theorem recordsProb498 (r : Draws498) :
    IsProbabilityMeasure (records (data498 r)) := by
  letI : IsProbabilityMeasure coin498 := coinProb498
  change IsProbabilityMeasure (Measure.pi (fun _ : Time cfg498 => coin498))
  infer_instance

theorem innerValue498 (r : Draws498) (w : Seed) :
    (∫ y, integrand (data498 r) (plan498 r) w y ∂records (data498 r)) =
      remainder498 r w := by
  letI : IsProbabilityMeasure (records (data498 r)) := recordsProb498 r
  simp [integrandValue498, integral_const]

theorem remainderIntegrable498 (r : Draws498) :
    Integrable (remainder498 r) r.law := by
  letI : IsProbabilityMeasure r.law := r.probability
  have hm : Measurable (remainder498 r) :=
    (measurable_const.sub ((r.measurableU 0).mul measurable_const)).sub
      ((r.measurableU 1).mul measurable_const)
  refine (integrable_const (μ := r.law) (1 : ℝ)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (remainderBounds498 r w).1]
  exact (remainderBounds498 r w).2

theorem wellDefined498 (r : Draws498) :
    wellDefined (data498 r) (plan498 r) := by
  letI : IsProbabilityMeasure (records (data498 r)) := recordsProb498 r
  constructor
  · filter_upwards with w
    constructor
    · rw [show integrand (data498 r) (plan498 r) w =
          fun _ => remainder498 r w from funext (integrandValue498 r w)]
      exact integrable_const _
    · simp [densityOne498, integral_const]
  · simp only [innerValue498]
    exact remainderIntegrable498 r

theorem privacy498 (r : Draws498) :
    privateOffers (data498 r) (plan498 r) := by
  intro x y x' y' t _ _ _ E _
  let b := (r.law {w | future (posted498 r w) t ∈ E}).toReal
  change b ≤ Real.exp ((1 : ℝ) + 1) * b + (1 / 4 + 1 / 4)
  have hn : 0 ≤ b := ENNReal.toReal_nonneg
  have he : 1 ≤ Real.exp ((1 : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (1 + 1) := Real.exp_le_exp.mpr (by norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr he) hn
  nlinarith

theorem feasible498 (r : Draws498) :
    feasible (data498 r) (raw498 r) := by
  refine ⟨?_, privacy498 r, ?_, wellDefined498 r, ?_⟩
  · intro x y x' y' w t _ _ _ _
    rfl
  · intro x y x' y' w t _ _ _ _ _
    rfl
  · intro x y _
    refine ⟨measurablePost498 r, ?_⟩
    filter_upwards with w
    intro t
    exact ⟨postOK498 r w t,
      Classical.choose_spec (historyExists498 r x y w) t⟩

def graphValue498 (r : Draws498) : ℝ :=
  ∫ w, remainder498 r w ∂r.law

theorem exactValue498 (r : Draws498) :
    regret (data498 r) (plan498 r) = graphValue498 r := by
  unfold regret
  simp only [innerValue498]
  rfl

theorem graphBound498 (r : Draws498) : graphValue498 r ≤ 1 := by
  letI : IsProbabilityMeasure r.law := r.probability
  have h := integral_mono (remainderIntegrable498 r)
    (integrable_const (μ := r.law) (1 : ℝ))
    (fun w => (remainderBounds498 r w).2)
  simpa [graphValue498, integral_const] using h

theorem referencePoint498 (r : Draws498) :
    PlanGraph.Reachable (model cfg498) (data498 r) (plan498 r)
      (graphValue498 r) := by
  exact ⟨raw498 r, feasible498 r, rfl, exactValue498 r⟩

-- 原稿允许策略中取探索期照抄 U、之后使用确定性序列 b 的子族。
-- 这些策略只读取当期允许使用的信息，且不需要读取任何需求或扰动。
def simplePolicy498 {Ω : Type} (U : Ω → Series cfg498)
    (b : Series cfg498) : Ω → Series cfg498 :=
  fun ω t => if t.val < 2 then U ω t else b t

-- f_mean 对任意有界可测的当期报价测试函数给出下述积分等式。
-- 同时保留需求支持、逐期可积性和原始路径收入可积性。
def incomeFacts498 {Ω : Type} [MeasurableSpace Ω]
    (r : Draws498) (μ : Measure Ω)
    (a Y : Ω → Series cfg498) : Prop :=
  Integrable (fun ω => actual (a ω) (Y ω)) μ ∧
  (∀ᵐ ω ∂μ, ∀ t, Y ω t ∈ (data498 r).support) ∧
  ∀ t : Time cfg498,
    Integrable (fun ω => Y ω t) μ ∧
    ∀ g : ℝ → ℝ, Measurable g → (∀ q, |g q| ≤ 1) →
      (∫ ω, g (a ω t) * Y ω t ∂μ) =
      (∫ ω, g (a ω t) * mean (data498 r) t (a ω t) ∂μ)

-- f_piAdm、f_explore、f_mean、f_obj 的必要片段。
-- 隐藏的允许报价过程集合可以含有其他任意策略。
-- 需求过程也允许随策略变化，未预设其与扰动的完整联合律。
def originalClause498 (Ω : Type) [MeasurableSpace Ω]
    (r : Draws498) (v : ℝ) : Prop :=
  ∃ (μ : Measure Ω) (U : Ω → Series cfg498)
    (Y : (Ω → Series cfg498) → Ω → Series cfg498)
    (admissible : Set (Ω → Series cfg498)),
    IsProbabilityMeasure μ ∧
    (∀ᵐ ω ∂μ, ∀ t, P0498.priceOK (U ω t)) ∧
    (∀ b : Series cfg498, (∀ t, P0498.priceOK (b t)) →
      simplePolicy498 U b ∈ admissible) ∧
    (∀ a ∈ admissible, incomeFacts498 r μ a (Y a)) ∧
    IsLUB {j : ℝ | ∃ a ∈ admissible,
      j = ∫ ω, actual (a ω) (Y a ω) ∂μ} v

def originalValue498 (r : Draws498) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (s : MeasurableSpace Ω), @originalClause498 Ω s r v

-- 若联合图将目标值解释为逐个公开方案的期望收入，则保留 f_piApply
-- 所产生的实际报价过程以及 f_obj 中该方案对应的期望收入。
def planClause498 (Ω : Type) [MeasurableSpace Ω]
    (r : Draws498) (P : Plan cfg498) (v : ℝ) : Prop :=
  ∃ (μ : Measure Ω) (seed : Ω → Seed)
    (a Y : Ω → Series cfg498),
    IsProbabilityMeasure μ ∧
    a = (fun ω => P.price (data498 r).context (Y ω) (seed ω)) ∧
    incomeFacts498 r μ a Y ∧
    v = ∫ ω, actual (a ω) (Y ω) ∂μ

def planValue498 (r : Draws498) (P : Plan cfg498) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (s : MeasurableSpace Ω), @planClause498 Ω s r P v

theorem supportNonneg498 (r : Draws498) (y : ℝ)
    (hy : y ∈ (data498 r).support) : 0 ≤ y := by
  change y ∈ ({0, 1} : Set ℝ) at hy
  rcases Set.mem_insert_iff.mp hy with h | h
  · rw [h]
  · rw [Set.mem_singleton_iff.mp h]
    exact zero_le_one

-- 后三期报价为 1，各期条件均值为 1/2。
-- 前两期收入非负，因此无需使用均匀分布的精确一阶矩即可严格区分目标值。
theorem incomeLower498 {Ω : Type} [MeasurableSpace Ω]
    (r : Draws498) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U a Y : Ω → Series cfg498)
    (hu : ∀ᵐ ω ∂μ, ∀ t, P0498.priceOK (U ω t))
    (ha : a = simplePolicy498 U (fun _ => 1))
    (hf : incomeFacts498 r μ a Y) :
    (3 : ℝ) / 2 ≤ ∫ ω, actual (a ω) (Y ω) ∂μ := by
  obtain ⟨hi, hy, ht⟩ := hf
  have hmean (t : Time cfg498) : (∫ ω, Y ω t ∂μ) = 1 / 2 := by
    have hm := (ht t).2 (fun _ => 1) measurable_const
      (fun _ => by norm_num)
    simpa [meanHalf498, integral_const] using hm
  have h₂ := (ht 2).1
  have h₃ := (ht 3).1
  have h₄ := (ht 4).1
  have h₃₄ : Integrable (fun ω => Y ω 3 + Y ω 4) μ :=
    h₃.add h₄
  have hlow :
      (∫ ω, Y ω 2 + (Y ω 3 + Y ω 4) ∂μ) ≤
      ∫ ω, actual (a ω) (Y ω) ∂μ := by
    apply integral_mono_ae (h₂.add h₃₄) hi
    filter_upwards [hu, hy] with ω hU hY
    rw [actual, sumFive498, ha]
    change Y ω 2 + (Y ω 3 + Y ω 4) ≤
      U ω 0 * Y ω 0 + (U ω 1 * Y ω 1 +
        (1 * Y ω 2 + (1 * Y ω 3 + 1 * Y ω 4)))
    have hn₀ := mul_nonneg (hU 0).1 (supportNonneg498 r _ (hY 0))
    have hn₁ := mul_nonneg (hU 1).1 (supportNonneg498 r _ (hY 1))
    linarith
  rw [integral_add h₂ h₃₄, integral_add h₃ h₄,
    hmean 2, hmean 3, hmean 4] at hlow
  linarith

theorem originalLower498 (r : Draws498) (v : ℝ)
    (hv : originalValue498 r v) : (3 : ℝ) / 2 ≤ v := by
  obtain ⟨Ω, s, h⟩ := hv
  letI : MeasurableSpace Ω := s
  obtain ⟨μ, U, Y, A, hprob, hu, hsimple, hprocess, hlub⟩ := h
  letI : IsProbabilityMeasure μ := hprob
  let a := simplePolicy498 U (fun _ => 1)
  have ha : a ∈ A :=
    hsimple (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hlow := incomeLower498 r μ U a (Y a) hu rfl (hprocess a ha)
  have hmax : (∫ ω, actual (a ω) (Y a ω) ∂μ) ≤ v :=
    hlub.1 ⟨a, ha, rfl⟩
  exact le_trans hlow hmax

theorem planLower498 (r : Draws498) (v : ℝ)
    (hv : planValue498 r (plan498 r) v) : (3 : ℝ) / 2 ≤ v := by
  obtain ⟨Ω, s, h⟩ := hv
  letI : MeasurableSpace Ω := s
  obtain ⟨μ, seed, a, Y, hprob, ha, hf, he⟩ := h
  letI : IsProbabilityMeasure μ := hprob
  let U : Ω → Series cfg498 := fun ω => r.u (seed ω)
  have hu : ∀ᵐ ω ∂μ, ∀ t, P0498.priceOK (U ω t) := by
    filter_upwards with ω
    exact r.validU (seed ω)
  have hap : a = simplePolicy498 U (fun _ => 1) := by
    rw [ha]
    rfl
  rw [he]
  exact incomeLower498 r μ U a Y hu hap hf

def fixedDraws498 : Draws498 where
  law := Measure.dirac (fun _ : ℕ => (0 : ℝ))
  probability := inferInstance
  u := fun _ _ => 1 / 2
  measurableU := fun _ => measurable_const
  validU := fun _ _ => ⟨by norm_num, by norm_num⟩
  tree := fun _ _ => 0
  fit := fun _ _ _ => 0

theorem fixedValue498 : graphValue498 fixedDraws498 = 1 / 2 := by
  unfold graphValue498
  have he : remainder498 fixedDraws498 = fun _ => (1 / 2 : ℝ) := by
    funext w
    norm_num [remainder498, fixedDraws498]
  rw [he]
  letI : IsProbabilityMeasure fixedDraws498.law := fixedDraws498.probability
  simp [integral_const]

theorem verified :
    (∀ (p : Parameter)
      (M : ModelJudge.Model (Input p) (Plan p) (Value p)),
      M.sense = ModelJudge.Sense.max →
      ¬ PlanGraph.Equivalent (model p) M) ∧
    ModelJudge.Attains (model cfg498) (data498 fixedDraws498)
      (plan498 fixedDraws498) (1 / 2) ∧
    (∀ r : Draws498,
      (model cfg498).accepts (data498 r) ∧
      PlanGraph.Reachable (model cfg498) (data498 r)
        (plan498 r) (graphValue498 r) ∧
      graphValue498 r ≤ 1 ∧
      (∀ M : ModelJudge.Model (Input cfg498) (Plan cfg498) (Value cfg498),
        (∀ z : M.Raw (data498 r), M.feasible (data498 r) z →
          originalValue498 r (M.value (data498 r) z) ∨
          planValue498 r (M.observe (data498 r) z) (M.value (data498 r) z)) →
        ¬ PlanGraph.Reachable M (data498 r) (plan498 r) (graphValue498 r) ∧
        ¬ PlanGraph.Equivalent (model cfg498) M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p M hm
    apply PlanGraph.differentSense
    rw [hm]
    exact (by decide : ModelJudge.Sense.min ≠ ModelJudge.Sense.max)
  · refine ⟨accepted498 fixedDraws498, raw498 fixedDraws498,
      feasible498 fixedDraws498, rfl, ?_⟩
    exact (exactValue498 fixedDraws498).trans fixedValue498
  · intro r
    refine ⟨accepted498 r, referencePoint498 r, graphBound498 r, ?_⟩
    intro M hM
    have hn : ¬ PlanGraph.Reachable M (data498 r)
        (plan498 r) (graphValue498 r) := by
      rintro ⟨z, hz, hp, hv⟩
      have hl : (3 : ℝ) / 2 ≤ M.value (data498 r) z := by
        rcases hM z hz with h | h
        · exact originalLower498 r _ h
        · rw [hp] at h
          exact planLower498 r _ h
      rw [hv] at hl
      linarith [graphBound498 r]
    refine ⟨hn, ?_⟩
    intro he
    exact hn ((he.2 (data498 r) (accepted498 r) _ _).mp (referencePoint498 r))

end
#check _root_.verified
#print axioms verified
