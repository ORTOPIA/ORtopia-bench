import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- TYPE: contradiction
-- IDS: in_hospsel, in_notrans, def_omega, def_transfer, def_traj, def_Rset, def_Xset, con_policy, def_cost, def_Jmu, obj
-- CLAIM: 一辆车、两个基地、一个医院、一个呼叫，运送与不运送各以 1/2 的概率发生。
-- 参考模型接受此输入，存在可行公开策略，且每个策略的参考目标值均为 1/2。
-- 原稿对同一 h 同时要求医院概率和为 1 以及该和加 q₀ 为 1，故只能有 q₀=0 或 q₀=1。
-- 证明任何保留该片段并实现给定事件分布的模型均不可能与参考模型图等价。
-- LINK: 固定两个基地分别在 (0,0)、(2,0)，医院在 (1,0)，行程时间为欧氏距离。
-- 初态时钟 1，车辆从第一基地出发，紧急呼叫位于第二基地，到达时间为 1。
-- 时钟 3 到场，时钟 4 服务结束，不运送即在现场所在基地恢复待命，运送则前往唯一医院。
-- 时钟 5 到医院，6 完成交接，7 到所选基地。无后续呼叫，终止后的待命状态用恒等延拓。
-- 取 T=1、Δ=1、α=1/2。可取一个单位面积区域，时刻 1 后强度几乎处处为零，
-- 在各整数时刻取单位强度，从而各实际评估时刻及其整数投影时刻的总速率均为正。
-- 这是题面允许的混合运送律，医院条件选择概率为 1，公开分支概率各为 1/2。
-- 形式化的是该呼叫的两个原始归一化条件和实际第二步事件分布，保留隐藏的 q₀、h 和自然更新。
-- 结论要求可行提升确实实现该片段，不以仅修改 accepts 排除输入。未将采样策略等同于在线策略。

noncomputable section

open WholeReference
open Classical
open scoped BigOperators

inductive P526State where
  | outbound
  | scene
  | released
  | toHospital
  | hospital
  | finished
  | idleA
  | idleB

abbrev p526Param : Parameter where
  World := Bool
  EventState := P526State
  nAmbulance := 1
  nBase := 2

def p526Clock : P526State → ℝ
  | .outbound => 1
  | .scene => 3
  | .released => 4
  | .toHospital => 4
  | .hospital => 5
  | .finished => 6
  | .idleA => 7
  | .idleB => 7

def p526Step (_ : ℕ) (w : Bool) (s : P526State)
    (a : Fin 1 → Fin 2 → ℕ) : P526State :=
  match s with
  | .outbound => .scene
  | .scene => if w then .toHospital else .released
  | .released => .released
  | .toHospital => .hospital
  | .hospital => .finished
  | .finished => if a 0 0 = 1 then .idleA else .idleB
  | .idleA => .idleA
  | .idleB => .idleB

def p526Iter (s : P526State) (g : ℕ → P526State → P526State) :
    ℕ → P526State :=
  Nat.rec (motive := fun _ => P526State) s g

def p526Data : Input p526Param where
  initial := P526State.outbound
  horizon := 1
  threshold := 1
  discount := 1 / 2
  finishHospital := fun s _ => s = P526State.finished
  eventTime := p526Clock
  atScene := fun s t =>
    s = P526State.outbound ∧ t = P526State.scene
  urgent := fun s t =>
    s = P526State.outbound ∧ t = P526State.scene
  callTime := fun _ _ => 1
  step := p526Step
  iterateEvent := p526Iter
  powReal := fun a t => a ^ t
  countSeries := fun c => ∑' k, c k
  expectation := fun z => (z false + z true) / 2

def p526Row (s : P526State) (_ : Fin 1) (b : Fin 2) : ℕ :=
  if s = P526State.finished ∧ b = 0 then 1 else 0

def p526Plan : Plan p526Param where
  route := p526Row

theorem p526Accepted : (model p526Param).accepts p526Data := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : ℝ) ≥ 0 ∧ 0 ≤ (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1
    norm_num
  · intro s
    change p526Clock s ≥ 0
    cases s <;> norm_num [p526Clock]
  · intro g
    exact ⟨rfl, fun _ => rfl⟩
  · intro _ i j _
    exact Subsingleton.elim i j

theorem p526Feasible :
    (model p526Param).feasible p526Data p526Plan := by
  intro s i
  constructor
  · intro b
    change p526Row s i b = 0 ∨ p526Row s i b = 1
    unfold p526Row
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hs : s = P526State.finished
    · subst s
      simp [p526Plan, p526Row, p526Data, p526Param,
        Fin.sum_univ_two, h10]
    · simp [p526Plan, p526Row, p526Data, p526Param,
        Fin.sum_univ_two, hs, h10]

def p526Path (d : Input p526Param) (x : Plan p526Param)
    (w : Bool) : ℕ → P526State :=
  d.iterateEvent d.initial (fun k s => d.step k w s (x.route s))

theorem p526NoReturn (k : ℕ) (w : Bool) (s : P526State)
    (a : Fin 1 → Fin 2 → ℕ) :
    p526Step k w s a ≠ P526State.outbound := by
  by_cases ha : a 0 0 = 1 <;>
    cases w <;> cases s <;> simp [p526Step, ha]

theorem p526LaterState (x : Plan p526Param) (w : Bool) (k : ℕ) :
    p526Path p526Data x w (k + 1) ≠ P526State.outbound := by
  exact p526NoReturn k w (p526Path p526Data x w k)
    (x.route (p526Path p526Data x w k))

def p526Term (d : Input p526Param) (x : Plan p526Param)
    (w : Bool) (k : ℕ) : ℝ :=
  d.powReal d.discount (d.eventTime (p526Path d x w k)) *
    (if d.eventTime (p526Path d x w k) ≤ d.horizon ∧
        d.atScene (p526Path d x w k) (p526Path d x w (k + 1)) ∧
        d.urgent (p526Path d x w k) (p526Path d x w (k + 1)) ∧
        d.eventTime (p526Path d x w (k + 1)) -
          d.callTime (p526Path d x w k) (p526Path d x w (k + 1)) >
            d.threshold
     then 1 else 0)

-- 同一命题的判定实例唯一，故指示函数不依赖判定实例的选取。
theorem p526IndicatorCongr (a : ℝ) (b : Prop) (i j : Decidable b) :
    a * (@ite ℝ b i 1 0) = a * (@ite ℝ b j 1 0) := by
  rw [Subsingleton.elim i j]

-- 将参考目标逐项展开，保留原有的轨迹递推、绝对时刻折扣和期望。
theorem p526ValueExpansion (d : Input p526Param) (x : Plan p526Param) :
    (model p526Param).value d x =
      d.expectation (fun w => d.countSeries (p526Term d x w)) := by
  apply congrArg d.expectation
  funext w
  apply congrArg d.countSeries
  funext k
  unfold p526Term p526Path
  exact p526IndicatorCongr _ _ _ _

-- 首次转移恰在规划终点开始，后继在终点之后，响应时间 2 严格大于 1。
theorem p526FirstTerm (x : Plan p526Param) (w : Bool) :
    p526Term p526Data x w 0 = 1 / 2 := by
  have h0 : p526Path p526Data x w 0 = P526State.outbound := rfl
  have h1 : p526Path p526Data x w (0 + 1) = P526State.scene := rfl
  unfold p526Term
  rw [h0, h1]
  norm_num [p526Data, p526Clock, Real.rpow_one]

theorem p526OtherTerms (x : Plan p526Param) (w : Bool) (k : ℕ) :
    p526Term p526Data x w (k + 1) = 0 := by
  have hn : ¬ p526Data.atScene
      (p526Path p526Data x w (k + 1))
      (p526Path p526Data x w (k + 1 + 1)) := by
    intro h
    exact p526LaterState x w k h.1
  unfold p526Term
  rw [if_neg, mul_zero]
  intro h
  exact hn h.2.1

theorem p526Series (x : Plan p526Param) (w : Bool) :
    (∑' k : ℕ, p526Term p526Data x w k) = 1 / 2 := by
  rw [tsum_eq_single 0]
  · exact p526FirstTerm x w
  · intro k hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ n => exact p526OtherTerms x w n

theorem p526Value (x : Plan p526Param) :
    (model p526Param).value p526Data x = (1 / 2 : ℝ) := by
  rw [p526ValueExpansion]
  change ((∑' k : ℕ, p526Term p526Data x false k) +
    (∑' k : ℕ, p526Term p526Data x true k)) / 2 = (1 / 2 : ℝ)
  rw [p526Series x false, p526Series x true]
  norm_num

theorem p526ReferencePoint :
    PlanGraph.Reachable (model p526Param) p526Data p526Plan
      (1 / 2 : ℝ) := by
  exact ⟨p526Plan, p526Feasible, rfl, p526Value p526Plan⟩

-- 对任意实值检验函数给出第二步状态的分布。
-- 第一步确定到场，第二步的两个结局由同一呼叫的运送律决定。
def p526BranchLaw (d : Input p526Param) (x : Plan p526Param)
    (q : ℝ) (u : P526State) : Prop :=
  ∀ z : P526State → ℝ,
    d.expectation (fun w => z (p526Path d x w 2)) =
      q * z u + (1 - q) * z P526State.toHospital

theorem p526ActualLaw (x : Plan p526Param) :
    p526BranchLaw p526Data x (1 / 2) P526State.released := by
  intro z
  change (z P526State.released + z P526State.toHospital) / 2 =
    (1 / 2 : ℝ) * z P526State.released +
      (1 - 1 / 2 : ℝ) * z P526State.toHospital
  ring

def p526ReleasedIndicator : P526State → ℝ
  | .released => 1
  | _ => 0

theorem p526LawUnique {d : Input p526Param} {x : Plan p526Param}
    {q r : ℝ}
    (hq : p526BranchLaw d x q P526State.released)
    (hr : p526BranchLaw d x r P526State.released) :
    q = r := by
  have he := (hq p526ReleasedIndicator).symm.trans
    (hr p526ReleasedIndicator)
  change q * 1 + (1 - q) * 0 = r * 1 + (1 - r) * 0 at he
  simpa only [mul_one, mul_zero, add_zero] using he

-- 公开混合律的两种结局均有正概率，唯一医院的条件选择律正规化。
theorem p526PublicProbabilities :
    0 < (1 / 2 : ℝ) ∧
    0 < (1 - 1 / 2 : ℝ) ∧
    (∑ _i : Fin 1, (1 : ℝ)) = 1 ∧
    (1 / 2 : ℝ) + (1 - 1 / 2) * (∑ _i : Fin 1, (1 : ℝ)) = 1 := by
  norm_num [Fin.sum_univ_one]

-- 原稿两个输入公式逐字共用 h。第一条在可能运送时适用，
-- 第二条在可能不运送时适用。没有把第二条中的 h 改成 (1-q)h。
def p526Normalizations {m : ℕ} (q : ℝ) (h : Fin m → ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧
  (0 < 1 - q →
    (∀ i : Fin m, 0 ≤ h i) ∧ (∑ i : Fin m, h i) = 1) ∧
  (0 < q →
    0 ≤ q ∧ q + (∑ i : Fin m, h i) = 1)

-- 端点限制不依赖医院个数，也不依赖具体的医院概率向量。
theorem p526Endpoints {m : ℕ} {q : ℝ} {h : Fin m → ℝ}
    (hn : p526Normalizations q h) :
    q = 0 ∨ q = 1 := by
  obtain ⟨h0, h1, hHospital, hNoTransport⟩ := hn
  rcases eq_or_lt_of_le h0 with hz | hp
  · exact Or.inl hz.symm
  rcases eq_or_lt_of_le h1 with ho | hm
  · exact Or.inr ho
  have hs := (hHospital (sub_pos.mpr hm)).2
  have ht := (hNoTransport hp).2
  exfalso
  linarith only [hs, ht, hp]

-- 本实例只有一个医院。不运送有正概率时，自然更新为现场所在基地待命。
-- q、医院选择向量和自然更新全部在提升内部存在量化。
def p526OriginalFragment (d : Input p526Param)
    (x : Plan p526Param) : Prop :=
  ∃ (q : ℝ) (h : Fin 1 → ℝ) (u : P526State),
    p526Normalizations q h ∧
    (0 < q → u = P526State.released) ∧
    p526BranchLaw d x q u

-- 即使原稿在 q=0 时不指定自然更新，该项也不影响事件分布。
theorem p526FragmentRestriction {d : Input p526Param}
    {x : Plan p526Param} (hf : p526OriginalFragment d x) :
    p526BranchLaw d x 0 P526State.released ∨
    p526BranchLaw d x 1 P526State.released := by
  obtain ⟨q, h, u, hn, hu, hl⟩ := hf
  rcases p526Endpoints hn with hz | ho
  · left
    subst q
    intro z
    simpa only [zero_mul] using hl z
  · right
    subst q
    have he := hu zero_lt_one
    rw [he] at hl
    exact hl

theorem p526MixedImpossible {d : Input p526Param}
    {x : Plan p526Param}
    (hm : p526BranchLaw d x (1 / 2) P526State.released) :
    ¬ p526OriginalFragment d x := by
  intro hf
  rcases p526FragmentRestriction hf with h0 | h1
  · have he := p526LawUnique h0 hm
    norm_num at he
  · have he := p526LawUnique h1 hm
    norm_num at he

theorem p526NoCompletion (x : Plan p526Param) :
    ¬ p526OriginalFragment p526Data x := by
  exact p526MixedImpossible (p526ActualLaw x)

-- 忠实性只要求每个可行提升在这一个实际呼叫上满足上述必要片段。
-- 不限制其余隐藏变量的类型、数量、目标实现或提交模型的接受谓词。
theorem verified :
    (model p526Param).accepts p526Data ∧
    PlanGraph.Reachable (model p526Param) p526Data p526Plan
      (1 / 2 : ℝ) ∧
    (∀ x : Plan p526Param,
      (model p526Param).value p526Data x = (1 / 2 : ℝ) ∧
      p526BranchLaw p526Data x (1 / 2) P526State.released ∧
      ¬ p526OriginalFragment p526Data x) ∧
    ∀ m : ModelJudge.Model (Input p526Param) (Plan p526Param)
        (Value p526Param),
      (∀ y : m.Raw p526Data, m.feasible p526Data y →
        p526OriginalFragment p526Data (m.observe p526Data y)) →
      ¬ PlanGraph.Equivalent (model p526Param) m := by
  refine ⟨p526Accepted, p526ReferencePoint, ?_, ?_⟩
  · intro x
    exact ⟨p526Value x, p526ActualLaw x, p526NoCompletion x⟩
  · intro m hm he
    obtain ⟨y, hy, _, _⟩ :=
      (he.2 p526Data p526Accepted p526Plan (1 / 2 : ℝ)).mp
        p526ReferencePoint
    exact p526NoCompletion (m.observe p526Data y) (hm y hy)

end
#check _root_.verified
#print axioms verified
