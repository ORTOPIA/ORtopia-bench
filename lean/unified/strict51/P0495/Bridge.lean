import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: waiting、reliability、intensity 对应 b、η、ρ，按 f42 有限和计算系数并核验 f43 唯一正根及有理夹界；trains 的 headway、transit 对应 H、L，四种约定均取空事件计划，公开目标为 ()。
-- ROWS: f07,f41,f42,f43,f56
-- CAVEAT: 全称界与仅筛选正根分开解释；前者排除全部输入，后者由参考允许 L=0 而原稿要求 L>0 分离。两者均为输入接受域差异，不声称共同合法输入上的派车差异。历史负期号按回放原点平移至非负观测时间。

abbrev P495Residual := ModelJudge.Model (Input p495Parameter)
  (Plan p495Parameter) (Value p495Parameter)

def p495Coefficient (b m : ℕ) (ρ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m,
    (((m - k) * m.factorial * m ^ b : ℕ) : ℝ) /
      ((k.factorial : ℝ) * ρ ^ (m + b + 1 - k))

def p495UniversalBound (d : Input p495Parameter) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ρ : ℝ, 0 < ρ →
    p495Coefficient d.waiting m ρ ≥ 1 / (1 - d.reliability)

-- 原稿位置编号从 1 开始，参考 Fin 下标从 0 开始。
def p495Rho (d : Input p495Parameter) (j n : ℕ) : ℝ :=
  if h : 0 < n ∧ n ≤ p495Parameter.slots j then
    d.intensity j ⟨n - 1, Nat.sub_lt_right_of_lt_add
      (by exact h.1) (by exact Nat.lt_succ_of_le h.2)⟩
  else 0

-- 有理上下界是原始输入的隐藏分量，须对所有正整数给出正有理数。
-- 根等式、唯一性和夹界按 f43 的实际位置范围检查。
def p495RootRows (d : Input p495Parameter) : Prop :=
  ∃ lo hi : ℕ → ℚ,
    (∀ n : ℕ, 0 < n → 0 < lo n ∧ 0 < hi n) ∧
    ∀ j ∈ p495Parameter.zones,
      p495Rho d j 0 = 0 ∧
      ∀ n : ℕ, 0 < n → n ≤ p495Parameter.slots j →
        let x := p495Rho d j n
        0 < x ∧
        p495Coefficient d.waiting n x = 1 / (1 - d.reliability) ∧
        (∀ y : ℝ, 0 < y →
          p495Coefficient d.waiting n y = 1 / (1 - d.reliability) →
          y = x) ∧
        (lo n : ℝ) ≤ x ∧ x ≤ (hi n : ℝ)

-- 单位置且 b=0 时，求和只有 k=0 项。
theorem p495OneCoefficient (x : ℝ) :
    p495Coefficient 0 1 x = 1 / x ^ 2 := by
  norm_num [p495Coefficient, Finset.sum_range_one, Nat.factorial]

-- 先在实数域独立证明夹界，避免有理数强制转换的化简改变根式。
theorem p495SqrtBounds :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) ∧
      Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
  have hs : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 :=
    Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (1 / 2 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  constructor
  · apply le_of_not_gt
    intro h
    have hsq := mul_self_le_mul_self hp.le h.le
    rw [← pow_two, hs] at hsq
    norm_num at hsq
  · apply le_of_not_gt
    intro h
    have hsq := mul_self_le_mul_self (show (0 : ℝ) ≤ 1 by norm_num) h.le
    rw [← pow_two, ← pow_two, hs] at hsq
    norm_num at hsq

theorem p495RootWitness (d : Input p495Parameter)
    (hb : d.waiting = 0)
    (he : d.reliability = 1 / 2)
    (hr : ∀ j (k : Fin (p495Parameter.slots j)),
      d.intensity j k = Real.sqrt (1 / 2)) :
    p495RootRows d := by
  refine ⟨fun _ => 1 / 2, fun _ => 1, ?_, ?_⟩
  · intro n hn
    norm_num
  intro j hj
  refine ⟨by simp [p495Rho], ?_⟩
  intro n hn hn'
  have hn1 : n = 1 :=
    Nat.le_antisymm hn' (Nat.succ_le_of_lt hn)
  subst n
  have hx : p495Rho d j 1 = Real.sqrt (1 / 2) := by
    unfold p495Rho
    rw [dif_pos ⟨by decide, by exact Nat.le_refl 1⟩]
    exact hr j _
  have hs : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 :=
    Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (1 / 2 : ℝ) :=
    Real.sqrt_pos.2 (by norm_num)
  dsimp only
  rw [hx, hb, he]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [p495OneCoefficient, hs]
    norm_num
  · intro y hy hy'
    rw [p495OneCoefficient] at hy'
    have hy2 : y ^ 2 = 1 - (1 / 2 : ℝ) := by
      simpa only [one_div, inv_inv] using
        congrArg (fun z : ℝ => z⁻¹) hy'
    have hy3 : y ^ 2 = 1 / 2 := by
      rw [hy2]
      norm_num
    calc
      y = Real.sqrt (y ^ 2) := (Real.sqrt_sq hy.le).symm
      _ = Real.sqrt (1 / 2) := by rw [hy3]
  · have hc : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [hc]
    exact p495SqrtBounds.1
  · have hc : ((1 : ℚ) : ℝ) = 1 := by norm_num
    rw [hc]
    exact p495SqrtBounds.2

theorem p495ActualRootRows : p495RootRows p495Input := by
  exact p495RootWitness p495Input rfl rfl (fun _ _ => rfl)

-- f07 对时刻表的每条连接要求严格正的 H 和 L。
-- 参考的有限非负半径直接嵌入原稿允许的扩展非负域。
def p495RailRows (d : Input p495Parameter) : Prop :=
  0 < d.k ∧ 0 ≤ d.radius ∧
    ∀ r ∈ d.trains, 0 < r.headway ∧ 0 < r.transit

-- true 保留 f42 明列的全称界，false 仅由选定根的等式推出根处界。
def p495InputRows (literal : Bool) (d : Input p495Parameter) : Prop :=
  p495RailRows d ∧
  0 < d.reliability ∧ d.reliability < 1 ∧
  p495RootRows d ∧
  (literal = true → p495UniversalBound d)

-- 全部关键输入条件同时进入接受谓词和原始输入提升。
-- 剩余模型任意，其决策可行性、公开投影和值均保持原义。
open SourceKernel ModelJudge in
def p495Candidate (literal : Bool) (m : P495Residual) : P495Residual where
  Raw := fun d => {x : m.Raw d // p495InputRows literal d}
  accepts := fun d => m.accepts d ∧ p495InputRows literal d
  feasible := fun d x => m.feasible d x.val
  observe := fun d x => m.observe d x.val
  value := fun d x => m.value d x.val
  sense := indexedSheet.sense

-- 直接以原稿有限和构造隐藏函数 F，保留所有正整数和正实数指标。
theorem p495DeriveFragment (d : Input p495Parameter)
    (h : p495InputRows true d) :
    p495PrintedFragment d := by
  have hb := h.2.2.2.2 rfl
  refine ⟨p495Coefficient d.waiting, ?_⟩
  intro n hn ρ hρ
  exact ⟨rfl, hb n hn ρ hρ⟩

-- m=1、ρ=1 给出 F₁(1)=1，与 0<η<1 要求的严格大于 1 的下界矛盾。
theorem p495LiteralRejects (m : P495Residual)
    (d : Input p495Parameter) :
    ¬ (p495Candidate true m).accepts d := by
  intro h
  exact p495PrintedImpossible d (p495DeriveFragment d h.2)

theorem p495LiteralSeparation (m : P495Residual) :
    ¬ PlanGraph.Equivalent (WholeReference.model p495Parameter)
      (p495Candidate true m) := by
  apply verified.2
  intro x hx
  exact p495DeriveFragment p495Input x.property

-- 筛根解释下原始算例满足所有上述输入行，故全称矛盾不能用于此解释。
theorem p495ScreenedOriginal :
    p495InputRows false p495Input := by
  refine ⟨?_, p495Input.valid.2.2.2.1,
    p495Input.valid.2.2.2.2.1, p495ActualRootRows, ?_⟩
  · norm_num [p495RailRows, p495Input]
  · intro h
    cases h

-- 参考历史期号 -3、-2、-1 的区间长度均为 4。
-- 以首期起点为坐标零点，回放起点对应 12，三期恰为 [0,4)、[4,8)、[8,12)。
def p495HistoryStart (period : ℤ) : ℝ :=
  ((period : ℝ) + 3) * p495Input.gap

theorem p495HistoryCoordinates :
    p495Input.history.map
      (fun b => (p495HistoryStart b.period,
        p495HistoryStart b.period + p495Input.gap)) =
      [(0, 4), (4, 8), (8, 12)] ∧
    p495HistoryStart 0 = 12 := by
  norm_num [p495HistoryStart, p495Input]

-- 第二个参考输入仅将真实连接 (0,1) 的运行时间从 1 改为 0。
-- 参考 valid 明确容许 L=0，保留其余所有输入及合法性证据。
def p495ZeroTransit : Input p495Parameter :=
  { p495Input with
    trains := [⟨0, 1, 0, 2, 0⟩]
    valid := by norm_num [p495Input]
    distinct := by simp [p495Input] }

-- 改动列车时间不影响唯一正根及有理夹界。
theorem p495ZeroTransitRoots :
    p495RootRows p495ZeroTransit := by
  exact p495RootWitness p495ZeroTransit rfl rfl (fun _ _ => rfl)

-- 初态只有一辆停驻空车，既无待执行停靠，也无请求。
-- 两个布尔轴分别枚举增量符号和整车流定义域，四条轨迹的目标均为 ()。
theorem p495ZeroTransitAttains :
    ModelJudge.Attains (WholeReference.model p495Parameter)
      p495ZeroTransit (fun _ _ => []) () := by
  exact p495QuietAttains p495ZeroTransit

-- f07 的量词遍历 TT，不依赖该连接是否被实际选用。
theorem p495ZeroTransitExcluded :
    ¬ p495RailRows p495ZeroTransit := by
  intro h
  have hL := (h.2.2 (⟨0, 1, 0, 2, 0⟩ : TransitReplay.Rail)
    (by simp [p495ZeroTransit])).2
  exact (lt_irrefl (0 : ℝ)) hL

theorem p495ScreenedRejects (m : P495Residual) :
    ¬ (p495Candidate false m).accepts p495ZeroTransit := by
  intro h
  exact p495ZeroTransitExcluded h.2.1

-- 参考接受该输入且确实达到空计划和单位值。
-- 任意剩余模型的同方案同值提升均须先提供 f07 的输入证据。
theorem p495ScreenedSeparation (m : P495Residual) :
    ¬ PlanGraph.Equivalent (WholeReference.model p495Parameter)
      (p495Candidate false m) := by
  intro heq
  have href := p495ZeroTransitAttains
  have hreach : PlanGraph.Reachable (p495Candidate false m)
      p495ZeroTransit (fun _ _ => []) () :=
    (heq.2 p495ZeroTransit href.1 (fun _ _ => []) ()).mp href.2
  obtain ⟨x, _, _, _⟩ := hreach
  exact p495ZeroTransitExcluded x.property.1

theorem strictResult : ∀ literal : Bool, ∀ m : P495Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p495Parameter)
      (p495Candidate literal m) := by
  intro literal m
  apply PlanGraph.Strict.refuted_iff.mpr
  cases literal with
  | false => exact p495ScreenedSeparation m
  | true => exact p495LiteralSeparation m

end
#print axioms strictResult
