import WholeReference
import PlanGraph
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: f_gamma_single, c_one_route, c_base, obj
-- CLAIM: 一个情形、一架飞机、两个同机场基地各需求一架。提前取消唯一航班、
-- 选择空闲路线且两个基地缺机均为零的公开方案，在参考模型中可行且费用为一。
-- 原稿三个必要公式却推出总需求不超过飞机总数加总缺机数，故该方案的任何提升均不可能。
-- 对每个忠实保留这三个公式及公开缺机记录的模型，证明其与参考模型的方案费用图不等价。
-- LINK: 题面及参考输入均未要求不同基地对应不同机场。实例有两个机场，飞机在机场零，
-- 两个基地均位于机场零。唯一航班从机场零飞到机场一，原定及实际起飞时刻为一，
-- 到达时刻为二，恢复时限为三，两个起降时隙容量均为一，属于公开输入域。
-- 原稿可将飞机初始基地指定为第一个基地，空闲路线仅归属该基地，飞行路线终点
-- 不属于两个需求基地。证明允许任意有限路线数及任意隐藏归属和选择记录，
-- 甚至不要求它们满足其余路线限制，故不依赖某个特定归属或某个特定提升。
-- 参考模型按终点机场相等分别计入两个基地。以下直接验证参考接受、可行性与费用，
-- 原稿部分仅使用所列三个必要公式，不对其余公式另作等价断言。

open WholeReference
open scoped BigOperators

noncomputable section

abbrev p80Parameter : Parameter where
  flights := 1
  aircraft := 1
  airports := 2
  scenarios := 1
  bases := 2
  copies := fun _ => 1
  slots := fun _ => 2

def p80Input : Input p80Parameter where
  probability := fun _ => 1
  advanceCost := fun _ => 1
  liveCost := fun _ _ => 2
  shortageCost := fun _ => 1
  required := fun _ => 1
  baseAirport := fun _ => 0
  startAirport := fun _ _ => 0
  ready := fun _ _ => 0
  horizon := fun _ => 3
  copyOf := fun _ _ => 0
  origin := fun _ => 0
  dest := fun _ => 1
  scheduled := fun _ => 1
  departure := fun _ _ => 1
  arrival := fun _ _ => 2
  compatible := fun _ _ _ => true
  turn := fun _ _ _ _ => 0
  swapCost := fun _ _ => 0
  delayCost := fun _ _ => 0
  departureInSlot := fun _ o _ => decide (o.val = 0)
  arrivalInSlot := fun _ o _ => decide (o.val = 1)
  capacity := fun _ _ => 1

def p80Plan : Plan p80Parameter where
  advanceCancel := fun _ => true
  liveCancel := fun _ _ => false
  route := fun _ _ => some []
  shortage := fun _ _ => 0

def p80Bit (b : Bool) : ℕ := if b then 1 else 0

-- n 是路线总体的大小。γ、z、v 保留原稿各自的指标顺序。
-- 最后一项将原稿缺机变量逐项对应到公开方案的缺机记录。
def p80Fragment {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∃ (n : ℕ) (γ : B p → Fin n → Bool)
    (z : A p → S p → Fin n → Bool) (v : B p → S p → ℕ),
    (∀ r, (∑ b, p80Bit (γ b r)) ≤ 1) ∧
    (∀ a s, (∑ r, p80Bit (z a s r)) ≤ 1) ∧
    (∀ b s, d.required b ≤
      (∑ a, ∑ r, p80Bit (γ b r) * p80Bit (z a s r)) + v b s) ∧
    (∀ b s, v b s = x.shortage s b)

-- 对任意隐藏路线总体求和，逐路线使用 f_gamma_single，
-- 再逐飞机使用 c_one_route，最后结合 c_base。
theorem p80Aggregate {p : Parameter} {d : Input p} {x : Plan p}
    (h : p80Fragment d x) (s : S p) :
    (∑ b, d.required b) ≤ p.aircraft + ∑ b, x.shortage s b := by
  obtain ⟨n, γ, z, v, hg, hz, hb, hv⟩ := h
  calc
    (∑ b, d.required b) ≤
        ∑ b, ((∑ a, ∑ r : Fin n,
          p80Bit (γ b r) * p80Bit (z a s r)) + x.shortage s b) := by
      apply Finset.sum_le_sum
      intro b _
      rw [← hv b s]
      exact hb b s
    _ ≤ p.aircraft + ∑ b, x.shortage s b := by
      rw [Finset.sum_add_distrib]
      apply Nat.add_le_add_right
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _a : A p, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro a _
          rw [Finset.sum_comm]
          refine le_trans ?_ (hz a s)
          apply Finset.sum_le_sum
          intro r _
          rw [← Finset.sum_mul]
          simpa only [one_mul] using
            Nat.mul_le_mul_right (p80Bit (z a s r)) (hg r)
        _ = p.aircraft := by
          simp [A, Finset.sum_const, nsmul_eq_mul]

theorem p80Excluded : ¬ p80Fragment p80Input p80Plan := by
  intro h
  have ht := p80Aggregate h (0 : S p80Parameter)
  change (∑ _b : Fin 2, (1 : ℕ)) ≤
    (1 : ℕ) + ∑ _b : Fin 2, (0 : ℕ) at ht
  norm_num [Finset.sum_const, nsmul_eq_mul] at ht

theorem p80Accepted : (model p80Parameter).accepts p80Input := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    change (0 : ℝ) < 1
    exact zero_lt_one
  · change (∑ _s : Fin 1, (1 : ℝ)) = 1
    simp [Finset.sum_const]
  · intro s f
    change (1 : ℝ) < 2
    norm_num
  · intro b
    change (0 : ℝ) ≤ 1
    exact zero_le_one
  · intro s c
    change (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2
    norm_num
  · intro s a f g
    change (0 : ℝ) ≤ 0
    exact le_rfl

theorem p80AircraftSum {M : Type} [AddCommMonoid M]
    (f : A p80Parameter → M) :
    (∑ a, f a) = f 0 := by
  change (∑ a : Fin 1, f a) = f 0
  simp [Fin.sum_univ_succ]

theorem p80Feasible :
    (model p80Parameter).feasible p80Input p80Plan := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s a cs hs
    change some ([] : List (Copy s)) = some cs at hs
    have he : ([] : List (Copy s)) = cs := Option.some.inj hs
    subst cs
    constructor
    · exact List.nodup_nil
    · change (0 : ℝ) ≤ 3
      norm_num
  · intro s f
    rw [p80AircraftSum]
    all_goals rfl
  · intro s o
    change (∑ _a : Fin 1, (0 : ℤ)) ≤ 1
    simp
  · intro s b
    change (1 : ℤ) ≤ (∑ _a : Fin 1, (1 : ℤ)) + 0
    simp [Finset.sum_const]

theorem p80Value :
    (model p80Parameter).value p80Input p80Plan = 1 := by
  change
    (∑ _f : Fin 1, (1 : ℝ) * ((1 : ℤ) : ℝ)) +
      (∑ _s : Fin 1, (1 : ℝ) *
        ((∑ _f : Fin 1, (2 : ℝ) * ((0 : ℤ) : ℝ)) +
          (∑ _a : Fin 1, (0 : ℝ)) +
          (∑ _b : Fin 2, (1 : ℝ) * ((0 : ℕ) : ℝ)))) = 1
  simp [Finset.sum_const]

theorem p80Reachable :
    PlanGraph.Reachable (model p80Parameter) p80Input p80Plan 1 := by
  exact ⟨p80Plan, p80Feasible, rfl, p80Value⟩

theorem verified :
    ∀ m : ModelJudge.Model (Input p80Parameter) (Plan p80Parameter)
      (Value p80Parameter),
      (∀ t : m.Raw p80Input, m.feasible p80Input t →
        p80Fragment p80Input (m.observe p80Input t)) →
      ¬ PlanGraph.Equivalent (model p80Parameter) m := by
  intro m hfaith heq
  have hr := (heq.2 p80Input p80Accepted p80Plan 1).mp p80Reachable
  obtain ⟨t, ht, ho, _⟩ := hr
  have hc := hfaith t ht
  rw [ho] at hc
  exact p80Excluded hc

end
#check _root_.verified
#print axioms verified
