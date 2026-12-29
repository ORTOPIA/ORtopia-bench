import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: graph
-- IDS: data_restrictions, assignment, schedule, selected_service, delay_bounds, delay_risk, overtime_bounds, information_timing, objective, beta_boundary
-- CLAIM: 取 N=M=K=T=r₁=1，β=1/2，ρ=0，a=1，观测值与容忍值均为零。
-- 对两个合法预约时刻，原稿可实现全部实数目标值，参考模型恰好可实现非负实数。
-- 特别地，y₁=0，η₀=-1，γ₀¹=1 给出原稿目标值 -1，参考模型的任何隐藏变量均无法实现该值。
-- LINK: 将原稿在此合法公开输入上的全部适用公式逐项标量化，保留安排变量、整数时刻、所选服务值及加班辅助变量。
-- 单预约使延迟约束为空，单情景满足信息定时，β<1 使奇异边界条款不触发。
-- 原稿严格使用 1/(1-β)，参考使用 1-1/β。对任何保留这些原稿可行提升及其公开方案和数值的模型证明整图不等价。
-- 不需要为 β=1 的扩展实数目标另定实数解释，也不以该边界的表示困难作为反例。

open WholeReference
open scoped BigOperators

noncomputable section

abbrev size431 : Parameter := ⟨0, 1, 1⟩

def input431 : Input size431 where
  count := fun _ => 1
  horizon := 1
  beta := 1 / 2
  radius := 0
  exponent := 1
  tolerance := fun _ => 0
  sample := fun _ _ _ => 0

def appointment431 (t : ℕ) : Plan size431 where
  patient := fun _ => (0 : Fin 1)
  time := fun _ => t

-- 原稿中的单元素数组用其唯一分量表示。
-- 延迟阈值和延迟比较记录的指标集为空，故它们各自只有唯一的空函数。
structure Literal431 where
  x : ℝ
  y : ℤ
  s : ℝ
  eta0 : ℝ
  gamma0 : ℝ

def literalFeasible431 (w : Literal431) : Prop :=
  (w.x = 0 ∨ w.x = 1) ∧
  w.x = 1 ∧
  w.x = (input431.count (0 : Fin 1) : ℝ) ∧
  0 ≤ w.y ∧
  w.y ≤ (input431.horizon : ℤ) ∧
  w.s = input431.sample (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) * w.x ∧
  (input431.horizon : ℝ) ≤ w.gamma0 ∧
  w.eta0 ≤ w.gamma0 ∧
  (w.y : ℝ) + w.s ≤ w.gamma0

-- 唯一类型由安排等式确定，非负整数时刻可无损转为自然数。
def literalObserve431 (w : Literal431) : Plan size431 :=
  appointment431 w.y.toNat

def literalValue431 (w : Literal431) : ℝ :=
  (1 / (1 - input431.beta)) * w.eta0 - (input431.horizon : ℝ) +
    (1 / ((size431.observations : ℝ) * input431.beta)) * w.gamma0

def literalGraph431 (q : Plan size431) (v : ℝ) : Prop :=
  ∃ w : Literal431,
    literalFeasible431 w ∧
    literalObserve431 w = q ∧
    literalValue431 w = v

abbrev Candidate431 :=
  ModelJudge.Model (Input size431) (Plan size431) (Value size431)

-- 只要求候选模型能表示每个原稿可行提升，允许任意额外私有变量。
def preservesLiteral431 (m : Candidate431) : Prop :=
  ∀ w : Literal431, literalFeasible431 w →
    ∃ z : m.Raw input431,
      m.feasible input431 z ∧
      m.observe input431 z = literalObserve431 w ∧
      m.value input431 z = literalValue431 w

theorem accepted431 :
    (model size431).accepts input431 ∧ input431.beta < 1 := by
  change accept input431 ∧ input431.beta < 1
  norm_num [accept, input431, Kind, size431, Fin.sum_univ_one]

-- 对任意目标值 v，取 b=max(v,0)，比较记录取 1+b。
-- 原稿的正阈值系数允许通过降低阈值实现任意负目标值。
def literalLift431 (t : ℕ) (v b : ℝ) : Literal431 where
  x := 1
  y := (t : ℤ)
  s := 0
  eta0 := (v - 1) / 2 - b
  gamma0 := 1 + b

theorem literalLiftCorrect431 (t : ℕ) (ht : t ≤ 1)
    (v b : ℝ) (hb : 0 ≤ b) (hvb : v ≤ b) :
    literalFeasible431 (literalLift431 t v b) ∧
    literalObserve431 (literalLift431 t v b) = appointment431 t ∧
    literalValue431 (literalLift431 t v b) = v := by
  have htR : (t : ℝ) ≤ 1 := by
    have h : (t : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr ht
    simpa using h
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Or.inr rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [literalLift431, input431]
    · change (0 : ℤ) ≤ (t : ℤ)
      exact Nat.cast_nonneg t
    · change (t : ℤ) ≤ ((1 : ℕ) : ℤ)
      exact Nat.cast_le.mpr ht
    · norm_num [literalLift431, input431]
    · change ((1 : ℕ) : ℝ) ≤ 1 + b
      rw [Nat.cast_one]
      exact le_add_of_nonneg_right hb
    · change (v - 1) / 2 - b ≤ 1 + b
      linarith
    · change ((t : ℤ) : ℝ) + 0 ≤ 1 + b
      rw [Int.cast_natCast, add_zero]
      exact htR.trans (le_add_of_nonneg_right hb)
  · simp [literalObserve431, literalLift431]
  · norm_num [literalValue431, literalLift431, input431, size431]
    ring

theorem literalAllValues431 (t : ℕ) (ht : t ≤ 1) (v : ℝ) :
    literalGraph431 (appointment431 t) v := by
  exact ⟨literalLift431 t v (max v 0),
    literalLiftCorrect431 t ht v (max v 0)
      (le_max_right _ _) (le_max_left _ _)⟩

-- 直接展开实际参考模型的目标函数，而非另设参考目标。
theorem referenceAmount431 (x : Raw size431) :
    (model size431).value input431 x =
      -x.etaOvertime - 1 + 2 * x.gammaOvertime (0 : Fin 1) := by
  change (1 - 1 / (1 / 2 : ℝ)) * x.etaOvertime -
      ((1 : ℕ) : ℝ) +
      (1 / (((1 : ℕ) : ℝ) * (1 / 2 : ℝ))) *
        (∑ n : Fin 1, x.gammaOvertime n) = _
  rw [Fin.sum_univ_one]
  norm_num

-- 对所有参考提升同时使用加班时域下界和阈值下界。
theorem referenceNonnegative431 (x : Raw size431)
    (hx : feasible input431 x) :
    0 ≤ (model size431).value input431 x := by
  rw [referenceAmount431]
  obtain ⟨_, _, _, _, _, _, _, hT, _, he⟩ := hx
  have ht : (1 : ℝ) ≤ x.gammaOvertime (0 : Fin 1) := by
    simpa [input431] using hT (0 : Fin 1)
  linarith only [ht, he (0 : Fin 1)]

-- 反过来，每个非负目标值都有实际参考提升。
def referenceLift431 (t : ℕ) (v : ℝ) : Raw size431 where
  toPlan := appointment431 t
  eta := fun _ => 0
  gamma := fun _ _ => 0
  etaOvertime := 1 + v
  gammaOvertime := fun _ => 1 + v

theorem referenceFeasible431 (t : ℕ) (ht : t ≤ 1)
    (v : ℝ) (hv : 0 ≤ v) :
    feasible input431 (referenceLift431 t v) := by
  have hT : ((1 : ℕ) : ℝ) ≤ 1 + v := by
    rw [Nat.cast_one]
    exact le_add_of_nonneg_right hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : (0 : Fin 1) = j := Subsingleton.elim _ _
    change (∑ _i : Fin 1, if (0 : Fin 1) = j then 1 else 0 : ℕ) = 1
    rw [Fin.sum_univ_one, if_pos hj]
  · intro l
    exact ht
  · intro a b _
    exact le_rfl
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro n
    exact hT
  · intro n k
    have hs : serviceSum input431 (referenceLift431 t v)
        k (size431.later + 1) n = 0 := by
      simp [serviceSum, input431]
    rw [hs, add_zero]
    change (t : ℝ) ≤ 1 + v
    have hcast : (t : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr ht
    exact hcast.trans hT
  · intro n
    exact le_rfl

theorem referenceGraph431 (t : ℕ) (ht : t ≤ 1) (v : ℝ) :
    PlanGraph.Reachable (model size431) input431 (appointment431 t) v ↔
      0 ≤ v := by
  constructor
  · rintro ⟨x, hx, _, hv⟩
    rw [← hv]
    exact referenceNonnegative431 x hx
  · intro hv
    refine ⟨referenceLift431 t v, referenceFeasible431 t ht v hv, rfl, ?_⟩
    rw [referenceAmount431]
    change -(1 + v) - 1 + 2 * (1 + v) = v
    ring

theorem candidateAllValues431 (m : Candidate431)
    (hm : preservesLiteral431 m) (t : ℕ) (ht : t ≤ 1) (v : ℝ) :
    PlanGraph.Reachable m input431 (appointment431 t) v := by
  obtain ⟨w, hw, hp, hv⟩ := literalAllValues431 t ht v
  obtain ⟨z, hz, hpz, hvz⟩ := hm w hw
  exact ⟨z, hz, hpz.trans hp, hvz.trans hv⟩

theorem verified :
    (model size431).accepts input431 ∧
    input431.beta < 1 ∧
    (∀ t : ℕ, t ≤ 1 → ∀ v : ℝ,
      literalGraph431 (appointment431 t) v ∧
      (PlanGraph.Reachable (model size431) input431
        (appointment431 t) v ↔ 0 ≤ v)) ∧
    (∀ m : Candidate431, preservesLiteral431 m →
      (∀ t : ℕ, t ≤ 1 → ∀ v : ℝ,
        PlanGraph.Reachable m input431 (appointment431 t) v) ∧
      ¬ PlanGraph.Equivalent (model size431) m) := by
  refine ⟨accepted431.1, accepted431.2, ?_, ?_⟩
  · intro t ht v
    exact ⟨literalAllValues431 t ht v, referenceGraph431 t ht v⟩
  · intro m hm
    refine ⟨candidateAllValues431 m hm, ?_⟩
    intro heq
    have hc : PlanGraph.Reachable m input431 (appointment431 0) (-1) :=
      candidateAllValues431 m hm 0 (by decide) (-1)
    have hr : PlanGraph.Reachable (model size431) input431
        (appointment431 0) (-1) :=
      (heq.2 input431 accepted431.1 (appointment431 0) (-1)).mpr hc
    have hn := (referenceGraph431 0 (by decide) (-1)).mp hr
    norm_num at hn

end
#check _root_.verified
#print axioms verified
