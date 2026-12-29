import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

-- TYPE: necessary
-- IDS: m_dom, R_def, z_def, z_restr, rhoN_def, lamN_def, lamN_pos, A_def, PiN_def, piN_dom, JN_def
-- CLAIM: 取单类、一个坐席、初始人数 2、到达率和服务率均为 2、放弃率 0、
-- 等待成本 2、罚金 1、折现率 1、θ=0，采用重载序列分支。
-- 参考模型接受该输入，策略 a(q)=min(1,q) 可行，精确目标值为 11/4。
-- 任何在该输入上保留原稿工作负荷份额定义及其声明域的模型均与参考模型图不等价。
-- LINK: 原稿符号 z 的声明域是严格开区间 (0,1)^m，同时 z_restr 要求份额和为 1。
-- 保留这个原始声明域，连同 R、z、ρᴺ、λᴺ 的存在量词和定义，不将其修正为 (0,1]。
-- 单类是题面及 m_dom 明确允许的公开输入，实际份额恰为 1，所有列出的数值定义均成立。
-- 矛盾发生在份额声明域，与隐藏变量的选取无关。证明使用实际有限队列分支的完整目标，
-- 不把有限队列成本与扩散成本混同，也不依赖其他随机过程或网格公式的解释。

open scoped BigOperators

noncomputable section

def p507Parameter : WholeReference.Parameter where
  nClass := 1
  Omega := Unit
  Cost := ENNReal

def p507State (k : ℕ) : Queue.State 1 := fun _ => k

def p507Data : Queue.Data 1 where
  servers := 1
  start := p507State 2
  lambda := fun _ => 2
  mu := fun _ => 2
  abandon := fun _ => 0
  penalty := fun _ => 1
  holding := fun _ => 2
  discount := 1
  theta := 0
  sequenceMode := true

def p507Input : WholeReference.Input p507Parameter :=
  Sum.inr p507Data

def p507Policy : Queue.Policy 1 :=
  fun q i => min 1 (q i)

-- 先单独记录原稿中的数值等式与正性条件，随后加上符号表中的严格声明域。
def p507Workload {m : ℕ} (d : Queue.Data m)
    (r ρ : ℝ) (z a : Fin m → ℝ) : Prop :=
  0 < r ∧
  r = (∑ j : Fin m, d.lambda j / d.mu j) ∧
  (∀ i, z i = (d.lambda i / d.mu i) / r) ∧
  ((∀ i, 0 < z i) ∧ (∑ i : Fin m, z i) = 1) ∧
  ρ = 1 - d.theta / Real.sqrt d.servers ∧
  (∀ i, a i =
      ((d.servers : ℝ) - d.theta * Real.sqrt d.servers) * z i * d.mu i ∧
    a i = ρ * (d.servers : ℝ) * z i * d.mu i) ∧
  ((∀ i, 0 < a i) ↔ d.theta < Real.sqrt d.servers)

def p507FrozenFragment {m : ℕ} (d : Queue.Data m) : Prop :=
  ∃ (r ρ : ℝ) (z a : Fin m → ℝ),
    (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
    p507Workload d r ρ z a

theorem p507BoundaryWitness :
    p507Workload p507Data 1 1 (fun _ => 1) (fun _ => 2) := by
  norm_num [p507Workload, p507Data, Fin.sum_univ_one, Real.sqrt_one]

theorem p507NoSingletonLift (d : Queue.Data 1) :
    ¬ p507FrozenFragment d := by
  rintro ⟨_, _, z, _, hz, hw⟩
  have hs : (∑ i : Fin 1, z i) = 1 := hw.2.2.2.1.2
  rw [Fin.sum_univ_one] at hs
  exact (ne_of_lt (hz 0).2) hs

theorem p507Accepted :
    (WholeReference.model p507Parameter).accepts p507Input := by
  change Queue.accepts p507Data
  norm_num [Queue.accepts, p507Data, Real.sqrt_one]

theorem p507Admissible (q : Queue.State 1) :
    Queue.action p507Data.servers q (p507Policy q) := by
  constructor
  · intro i
    exact min_le_right 1 (q i)
  · simp only [Queue.Class, Fin.sum_univ_one, p507Policy, p507Data]

theorem p507Arrival (i : Queue.Class 1) :
    Queue.arrival p507Data i = 2 := by
  norm_num [Queue.arrival, Queue.share, Queue.load, p507Data,
    Queue.Class, Fin.sum_univ_one, Real.sqrt_one]

theorem p507Up (k : ℕ) (i : Queue.Class 1) :
    Queue.up (p507State k) i = p507State (k + 1) := by
  funext j
  have h : j = i := Subsingleton.elim _ _
  subst j
  simp [Queue.up, p507State]

theorem p507Down (k : ℕ) (i : Queue.Class 1) :
    Queue.down (p507State k) i = p507State (k - 1) := by
  funext j
  have h : j = i := Subsingleton.elim _ _
  subst j
  simp [Queue.down, p507State]

-- 直接使用参考实现的第 n 次状态变化截停成本。
def p507Stopped (n k : ℕ) : ℝ :=
  Queue.stopped p507Data p507Policy n (p507State k)

theorem p507Step (n k : ℕ) :
    p507Stopped (n + 1) k =
      (2 * ((k : ℝ) - ((min 1 k : ℕ) : ℝ)) +
        (2 * p507Stopped n (k + 1) +
          if 0 < k then
            2 * ((min 1 k : ℕ) : ℝ) * p507Stopped n (k - 1)
          else 0)) /
      (1 + (2 + 2 * ((min 1 k : ℕ) : ℝ))) := by
  unfold p507Stopped
  rw [Queue.stopped]
  simp only [Queue.waiting, Queue.rate, Queue.departure, p507Arrival,
    Queue.Class, Fin.sum_univ_one, p507Up, p507Down]
  simp only [p507Data, p507Policy, p507State, zero_mul, add_zero]

theorem p507StepZero (n : ℕ) :
    p507Stopped (n + 1) 0 = 2 * p507Stopped n 1 / 3 := by
  rw [p507Step, min_eq_right (Nat.zero_le 1)]
  norm_num

theorem p507StepNext (n k : ℕ) :
    p507Stopped (n + 1) (k + 1) =
      (2 * (k : ℝ) +
        (2 * p507Stopped n (k + 1 + 1) + 2 * p507Stopped n k)) / 5 := by
  rw [p507Step, min_eq_left (show 1 ≤ k + 1 from Nat.succ_pos k),
    if_pos (show 0 < k + 1 from Nat.succ_pos k)]
  norm_num [Nat.add_sub_cancel]

-- 解出该策略的无限时域折现成本，并用显式误差界验证其确为截停成本的上确界。
def p507Exact (k : ℕ) : ℝ :=
  2 * (k : ℝ) - 2 + 3 * (1 / 2 : ℝ) ^ k

def p507Error (n k : ℕ) : ℝ :=
  (4 / 5 : ℝ) ^ n * (2 * (k : ℝ) + 10)

theorem p507ExactBounds (k : ℕ) :
    0 ≤ p507Exact k ∧ p507Exact k ≤ 2 * (k : ℝ) + 10 := by
  have hp : 0 ≤ (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ 1 := by
    induction k with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      constructor <;> linarith only [ih.1, ih.2]
  constructor
  · cases k with
    | zero => norm_num [p507Exact]
    | succ j =>
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      unfold p507Exact
      rw [Nat.cast_succ]
      linarith only [hj, hp.1]
  · unfold p507Exact
    linarith only [hp.2]

theorem p507ExactZero :
    p507Exact 0 = 2 * p507Exact 1 / 3 := by
  norm_num [p507Exact]

theorem p507ExactNext (k : ℕ) :
    p507Exact (k + 1) =
      (2 * (k : ℝ) +
        (2 * p507Exact (k + 1 + 1) + 2 * p507Exact k)) / 5 := by
  simp only [p507Exact, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem p507ErrorZero (n : ℕ) :
    p507Error (n + 1) 0 = 2 * p507Error n 1 / 3 := by
  simp only [p507Error, Nat.cast_zero, Nat.cast_one, pow_succ]
  ring

theorem p507ErrorNext (n k : ℕ) :
    p507Error (n + 1) (k + 1) =
      (2 * p507Error n (k + 1 + 1) + 2 * p507Error n k) / 5 := by
  simp only [p507Error, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem p507Sandwich (n k : ℕ) :
    p507Stopped n k ≤ p507Exact k ∧
    p507Exact k ≤ p507Stopped n k + p507Error n k := by
  induction n generalizing k with
  | zero =>
    simpa only [p507Stopped, Queue.stopped, p507Error, pow_zero,
      one_mul, zero_add] using p507ExactBounds k
  | succ n ih =>
    cases k with
    | zero =>
      obtain ⟨hu, hl⟩ := ih 1
      rw [p507StepZero, p507ExactZero, p507ErrorZero]
      constructor <;> linarith only [hu, hl]
    | succ k =>
      obtain ⟨hu₁, hl₁⟩ := ih (k + 1 + 1)
      obtain ⟨hu₂, hl₂⟩ := ih k
      rw [p507StepNext, p507ExactNext, p507ErrorNext]
      constructor
      · linarith only [hu₁, hu₂]
      · linarith only [hl₁, hl₂]

-- 在初始人数为 2 时，归纳证明误差乘以 n+4 始终不超过 56。
-- 结合实数的阿基米德性质即可排除截停成本上确界与精确解之间的正间隙。
theorem p507ErrorBound (n : ℕ) :
    ((n : ℝ) + 4) * p507Error n 2 ≤ 56 := by
  induction n with
  | zero =>
    norm_num [p507Error]
  | succ n ih =>
    have hstep :
        p507Error (n + 1) 2 = (4 / 5 : ℝ) * p507Error n 2 := by
      unfold p507Error
      rw [pow_succ]
      ring
    have hnonneg : 0 ≤ p507Error n 2 := by
      unfold p507Error
      exact mul_nonneg (pow_nonneg (by norm_num) n) (by norm_num)
    rw [Nat.cast_succ, hstep]
    calc
      _ = ((n : ℝ) + 4) * p507Error n 2 -
          (n : ℝ) * p507Error n 2 / 5 := by ring
      _ ≤ ((n : ℝ) + 4) * p507Error n 2 :=
        sub_le_self _ (div_nonneg
          (mul_nonneg (Nat.cast_nonneg n) hnonneg) (by norm_num))
      _ ≤ 56 := ih

theorem p507QueueValue :
    (Queue.finite 1).value p507Data p507Policy =
      ENNReal.ofReal (11 / 4) := by
  change (⨆ n : ℕ, ENNReal.ofReal (p507Stopped n 2)) =
    ENNReal.ofReal (11 / 4)
  let t : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (p507Stopped n 2)
  have he : p507Exact 2 = 11 / 4 := by
    norm_num [p507Exact]
  have hu : t ≤ ENNReal.ofReal (11 / 4) := by
    rw [← he]
    apply iSup_le
    intro n
    exact ENNReal.ofReal_le_ofReal (p507Sandwich n 2).1
  change t = ENNReal.ofReal (11 / 4)
  refine le_antisymm hu ?_
  have ht : t ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hu (by simp))
  have hm (n : ℕ) : p507Stopped n 2 ≤ t.toReal := by
    have hsub : ENNReal.ofReal (p507Stopped n 2) ≤ t :=
      le_iSup (fun j : ℕ => ENNReal.ofReal (p507Stopped j 2)) n
    by_cases h : 0 ≤ p507Stopped n 2
    · simpa only [ENNReal.toReal_ofReal h] using
        ENNReal.toReal_mono ht hsub
    · exact (lt_of_not_ge h).le.trans ENNReal.toReal_nonneg
  have hlim : p507Exact 2 - t.toReal ≤ 0 := by
    by_contra h
    have hpos : 0 < p507Exact 2 - t.toReal := lt_of_not_ge h
    obtain ⟨n, hn⟩ := Archimedean.arch (57 : ℝ) hpos
    rw [nsmul_eq_mul] at hn
    have hsmall : p507Exact 2 - t.toReal ≤ p507Error n 2 := by
      linarith only [hm n, (p507Sandwich n 2).2]
    have hcontr : (57 : ℝ) ≤ 56 := by
      calc
        (57 : ℝ) ≤ (n : ℝ) * (p507Exact 2 - t.toReal) := hn
        _ ≤ ((n : ℝ) + 4) * (p507Exact 2 - t.toReal) :=
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (by norm_num)) hpos.le
        _ ≤ ((n : ℝ) + 4) * p507Error n 2 :=
          mul_le_mul_of_nonneg_left hsmall
            (add_nonneg (Nat.cast_nonneg n) (by norm_num))
        _ ≤ 56 := p507ErrorBound n
    norm_num at hcontr
  have hr : (11 / 4 : ℝ) ≤ t.toReal := by
    linarith only [he, hlim]
  calc
    ENNReal.ofReal (11 / 4) ≤ ENNReal.ofReal t.toReal :=
      ENNReal.ofReal_le_ofReal hr
    _ = t := ENNReal.ofReal_toReal ht

theorem p507ReferencePoint :
    PlanGraph.Reachable (WholeReference.model p507Parameter)
      p507Input (Sum.inr p507Policy)
      (Sum.inr (ENNReal.ofReal (11 / 4))) := by
  refine ⟨p507Policy, ?_, rfl, ?_⟩
  · exact p507Admissible
  · change (Sum.inr ((Queue.finite 1).value p507Data p507Policy) :
        WholeReference.Value p507Parameter) =
      Sum.inr (ENNReal.ofReal (11 / 4))
    rw [p507QueueValue]

-- 仅要求候选模型的每个可行提升在这个输入上实现原稿片段。
-- 不限制候选模型的原始决策类型、其他辅助变量、观察函数或输入接受谓词。
theorem verified :
    ∀ candidate : ModelJudge.Model
        (WholeReference.Input p507Parameter)
        (WholeReference.Plan p507Parameter)
        (WholeReference.Value p507Parameter),
      (∀ y : candidate.Raw p507Input,
        candidate.feasible p507Input y → p507FrozenFragment p507Data) →
      ¬ PlanGraph.Equivalent (WholeReference.model p507Parameter) candidate := by
  intro candidate hfaith hequiv
  have hreach :=
    (hequiv.2 p507Input p507Accepted
      (Sum.inr p507Policy)
      (Sum.inr (ENNReal.ofReal (11 / 4)))).mp p507ReferencePoint
  obtain ⟨y, hy, _, _⟩ := hreach
  exact p507NoSingletonLift p507Data (hfaith y hy)

end
#check _root_.verified
#print axioms verified
