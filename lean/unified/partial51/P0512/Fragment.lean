import WholeReference
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: p_data, d_jump, d_W, d_W0m, d_HW, c_promise, d_C, d_U, p_ref, d_Cref
-- CLAIM: 取 μ=1、基础率=0、R=3、r=ρ=1、b=c=0、K=1/2、承诺上限100。
-- 立即开工，首次成功支付1并永久停工。精确参考模型接受该公开输入，
-- 该公开计划可行且利润为1/2。任何保留原稿下述必要跳跃条件的模型均不与参考图等价。
-- LINK: 单阶段、等待向量为空，参数属于公开标量域。取指数首次成功时间，
-- 用成功时的贴现因子作为均匀样本坐标，历史区分开工、工作、成功和终止之后。
-- 固定参考接口的外部算子，支付过程取初始付款加固定成功奖金这一子类。
-- 原稿 d_HW 在到达事件上明确令 Wᴺ=W，而 c_promise 的等价跳跃式另扣付款。
-- 两式在无随机切换的成功事件上强制付款为零，证明保留全部隐藏效用变量。
-- 只要求该片段在遵约规律下概率一成立，不要求逐样本成立。
-- 不补写偏离规律，不把指定参考合同等同于全部公开计划，也不声称给出完整原稿模型。

noncomputable section

open MeasureTheory
open Classical

set_option maxHeartbeats 800000

abbrev P512Sample := {u : ℝ // 0 < u ∧ u < 1}

abbrev P512Positive := {t : ℝ // 0 < t}

def p512SampleAt (s : ℝ) : P512Sample :=
  if h : 0 < s ∧ s < 1 then
    ⟨s, h⟩
  else
    ⟨1 / 2, by norm_num⟩

def p512PositiveAt (s : ℝ) : P512Positive :=
  if h : 0 < s then ⟨s, h⟩ else ⟨1, zero_lt_one⟩

def p512Mirror (u : P512Sample) : P512Sample :=
  ⟨1 - u.val, sub_pos.mpr u.property.2, sub_lt_self 1 u.property.1⟩

def p512Tau (u : P512Sample) : ℝ :=
  -Real.log u.val

theorem p512Tau_positive (u : P512Sample) : 0 < p512Tau u := by
  exact neg_pos.mpr (Real.log_neg u.property.1 u.property.2)

def p512Discount (r : ℝ) (u : P512Sample) : ℝ :=
  Real.exp (-r * p512Tau u)

theorem p512Discount_one (u : P512Sample) :
    p512Discount 1 u = u.val := by
  simp [p512Discount, p512Tau, Real.exp_log u.property.1]

-- 对均匀坐标及其反射取平均后积分，仍是同一个均匀概率律。
def p512Mean (f : P512Sample → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (f (p512SampleAt s) + f (p512Mirror (p512SampleAt s))) / 2

theorem p512Mean_sum (f : P512Sample → ℝ) (c : ℝ)
    (hs : ∀ u, f u + f (p512Mirror u) = 2 * c) :
    p512Mean f = c := by
  have he : ∀ u, (f u + f (p512Mirror u)) / 2 = c := by
    intro u
    rw [hs u]
    ring
  simp only [p512Mean, he, intervalIntegral.integral_const, sub_zero, one_smul]

theorem p512Mean_const (c : ℝ) :
    p512Mean (fun _ => c) = c := by
  apply p512Mean_sum
  intro u
  ring

inductive P512History where
  | initialNode
  | working (t : P512Positive)
  | success (u : P512Sample)
  | stopped (u : P512Sample) (elapsed : P512Positive)

abbrev p512Parameter : WholeReference.Parameter :=
  ⟨P512History, P512Sample⟩

def p512Paid : P512History → ℝ
  | .initialNode => 0
  | .working _ => 0
  | .success _ => 1
  | .stopped _ _ => 1

def p512Planned : P512History → ℕ
  | .initialNode => 1
  | .working _ => 1
  | .success _ => 2
  | .stopped _ _ => 2

def p512Arrivals : P512History → ℕ
  | .initialNode => 0
  | .working _ => 0
  | .success _ => 1
  | .stopped _ _ => 1

def p512Before : P512History → Prop
  | .initialNode => False
  | .working _ => True
  | .success _ => True
  | .stopped _ _ => False

def p512After : P512History → Prop
  | .initialNode => True
  | .working _ => True
  | .success _ => False
  | .stopped _ _ => False

-- 此处的计数在零时刻和首次成功以外均无跳跃。
def p512CountJump (d : P512History → ℕ) : P512History → ℕ
  | .initialNode => d .initialNode
  | .working _ => 0
  | .success u => d (.success u) - d .initialNode
  | .stopped _ _ => 0

def p512Impulse (l : P512History → ℝ) : P512History → ℝ
  | .initialNode => l .initialNode
  | .working _ => 0
  | .success u => l (.success u) - l .initialNode
  | .stopped _ _ => 0

def p512Bonus (l : P512History → ℝ) : ℝ :=
  p512Impulse l (.success (p512SampleAt (1 / 2)))

-- 工作时剩余奖金的条件贴现期望为奖金的一半。
def p512Post (l : P512History → ℝ) : P512History → ℝ
  | .initialNode => p512Bonus l / 2
  | .working _ => p512Bonus l / 2
  | .success _ => 0
  | .stopped _ _ => 0

def p512Gain (l : P512History → ℝ) : P512History → ℝ
  | .initialNode => p512Bonus l / 2
  | .working _ => p512Bonus l / 2
  | .success _ => p512Bonus l / 2
  | .stopped _ _ => 0

def p512Prior (l : P512History → ℝ) : P512History → ℝ
  | .initialNode => l .initialNode + p512Bonus l / 2
  | .working _ => p512Bonus l / 2
  | .success _ => p512Bonus l / 2
  | .stopped _ _ => 0

def p512WorkingIntegral (f : P512History → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioo (0 : ℝ) t, f (.working (p512PositiveAt s))

def p512TimeIntegral (f : P512History → ℝ) : P512History → ℝ
  | .initialNode => 0
  | .working t => p512WorkingIntegral f t.val
  | .success u => p512WorkingIntegral f (p512Tau u)
  | .stopped u t =>
      p512WorkingIntegral f (p512Tau u) +
        (∫ s in Set.Ioo (0 : ℝ) t.val,
          f (.stopped u (p512PositiveAt s)))

theorem p512Time_zero (f : P512History → ℝ) (h : P512History)
    (hw : ∀ t, f (.working t) = 0)
    (hs : ∀ u t, f (.stopped u t) = 0) :
    p512TimeIntegral f h = 0 := by
  cases h <;> simp [p512TimeIntegral, p512WorkingIntegral, hw, hs]

def p512ArrivalIntegral (f : P512History → ℝ) : P512History → ℝ
  | .initialNode => 0
  | .working _ => 0
  | .success u => f (.success u)
  | .stopped u _ => f (.success u)

def p512DiscountedTime (r : ℝ) (f : P512History → ℝ)
    (u : P512Sample) : ℝ :=
  (∫ s in Set.Ioo (0 : ℝ) (p512Tau u),
    Real.exp (-r * s) * f (.working (p512PositiveAt s))) +
  (∫ s in Set.Ioi (0 : ℝ),
    Real.exp (-r * (p512Tau u + s)) *
      f (.stopped u (p512PositiveAt s)))

def p512Data : WholeReference.Input p512Parameter where
  mu := 1
  baseRate := 0
  revenue := 3
  effort := 0
  operating := 0
  setup := 1 / 2
  rate := 1
  rho := 1
  cap := 100
  predictable := fun q => q = (fun _ => 0)
  integrableRate := fun q => q = (fun _ => 0)
  counting := fun d => d = p512Planned
  paymentProcess := fun l =>
    ∃ a k : ℝ, 0 ≤ a ∧ 0 ≤ k ∧ ∀ h, l h = a + k * p512Paid h
  flow := fun _ _ => 0
  impulse := p512Impulse
  initial := fun _ => .initialNode
  before := fun _ _ => p512Before
  after := fun _ _ => p512After
  switches := fun d _ => p512CountJump d
  priorPromise := fun l _ _ => p512Prior l
  promise := fun l _ _ => p512Post l
  arrivalGain := fun l _ _ => p512Gain l
  switchLoss := fun _ _ _ _ => 0
  timeIntegral := p512TimeIntegral
  arrivalIntegral := p512ArrivalIntegral
  switchIntegral := fun _ _ => 0
  discountedCount := p512Discount
  discountedPayments := fun r l u =>
    l .initialNode + p512Discount r u * p512Impulse l (.success u)
  discountedTime := p512DiscountedTime
  discountedChanges := fun r f u =>
    f .initialNode + p512Discount r u * f (.success u)
  expect := fun _ _ => p512Mean

def p512Plan : WholeReference.Plan p512Parameter where
  paid := p512Paid
  planned := p512Planned
  intensity := fun _ => 0

theorem p512Accepted :
    (WholeReference.model p512Parameter).accepts p512Data := by
  norm_num [WholeReference.model, p512Data]

theorem p512Feasible :
    (WholeReference.model p512Parameter).feasible p512Data p512Plan := by
  dsimp only [WholeReference.model, p512Data, p512Plan]
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 1, le_rfl, zero_le_one, ?_⟩
    intro h
    simp
  · intro u
    exact fun h => h
  · intro h
    cases h <;> norm_num [p512Paid, p512Impulse]
  · intro h
    cases h <;>
      norm_num [p512CountJump, p512Planned, p512After, p512Before, ne_eq]
  · intro h
    cases h <;> norm_num [p512After]
  · intro h
    cases h <;>
      norm_num [p512After, p512Gain, p512Bonus, p512Impulse, p512Paid]
  · intro h
    cases h <;>
      norm_num [p512Post, p512Bonus, p512Impulse, p512Paid]
  · intro h
    cases h <;>
      norm_num [p512Gain, p512Prior, p512Bonus, p512Impulse, p512Paid]
  · intro u
    rw [p512Mean_const]
    norm_num [p512Prior, p512Post, p512Bonus, p512Impulse, p512Paid]
  · intro h
    rw [p512Time_zero]
    · rw [p512Mean_const]
      cases h <;>
        norm_num [p512Post, p512ArrivalIntegral, p512Gain, p512Bonus,
          p512Impulse, p512Paid]
    · intro t
      norm_num [p512Prior, p512After, p512Gain, p512Bonus,
        p512Impulse, p512Paid]
    · intro u t
      norm_num [p512Prior, p512After, p512Gain]

theorem p512Value :
    (WholeReference.model p512Parameter).value p512Data p512Plan =
      (1 : ℝ) / 2 := by
  dsimp only [WholeReference.model, p512Data, p512Plan]
  apply p512Mean_sum
  intro u
  norm_num [p512Before, p512After, p512Paid, p512Impulse,
    p512Discount_one, p512Mirror]
  ring

theorem p512Reachable :
    PlanGraph.Reachable (WholeReference.model p512Parameter)
      p512Data p512Plan ((1 : ℝ) / 2) := by
  exact ⟨p512Plan, p512Feasible, rfl, p512Value⟩

-- 原稿在一个正时刻的必要事件片段。
-- 保留事前、事后、两种事件对应效用及两个有符号数额。
-- 只在相应事件发生时施加 d_HW，未规定事件集外的延拓。
def p512EventFragment (dn dq : ℕ) (dl : ℝ) : Prop :=
  ∃ wm w wn wq h hq : ℝ,
    (dn = 1 → wn = w ∧ h = wn - wm) ∧
    (dq = 1 → wq = w ∧ hq = wm - wq) ∧
    w - wm = h * (dn : ℝ) - hq * (dq : ℝ) - dl

theorem p512Event_forces_zero (dl : ℝ)
    (he : p512EventFragment 1 0 dl) : dl = 0 := by
  obtain ⟨wm, w, wn, wq, h, hq, hn, _, hj⟩ := he
  obtain ⟨hw, hh⟩ := hn rfl
  norm_num at hj
  linarith only [hw, hh, hj]

-- 对同一开工和停工安排，若成功前累计支付保持不变，
-- 则 d_jump 的付款跳额正是成功时累计支付减去初始累计支付。
-- good 是遵约规律下跳跃公式成立的满概率事件。
def p512Necessary (x : WholeReference.Plan p512Parameter) : Prop :=
  x.planned = p512Planned →
  x.intensity = (fun _ => 0) →
  (∀ t, x.paid (.working t) = x.paid .initialNode) →
  ∃ good : P512Sample → Prop,
    p512Data.expect x.planned x.intensity
      (fun u => if good u then 1 else 0) = 1 ∧
    ∀ u, good u → 0 < p512Tau u →
      p512EventFragment
        (p512CountJump p512Arrivals (.success u))
        (p512CountJump (fun _ => 0) (.success u))
        (p512Data.impulse x.paid (.success u))

theorem p512Original_excludes : ¬ p512Necessary p512Plan := by
  intro h
  obtain ⟨good, hprob, hevent⟩ := h rfl rfl (fun _ => rfl)
  have hnone : ∀ u, ¬ good u := by
    intro u hu
    have he := hevent u hu (p512Tau_positive u)
    change p512EventFragment 1 0 ((1 : ℝ) - 0) at he
    have hz := p512Event_forces_zero _ he
    norm_num at hz
  have hzero :
      (fun u => if good u then (1 : ℝ) else 0) =
        (fun _ : P512Sample => (0 : ℝ)) := by
    funext u
    exact if_neg (hnone u)
  change p512Mean (fun u => if good u then 1 else 0) = 1 at hprob
  rw [hzero, p512Mean_const] at hprob
  exact zero_ne_one hprob

-- 对任意私有提升及任意目标值，原稿片段都排除此公开计划。
theorem p512NoLift :
    ∀ m : ModelJudge.Model
      (WholeReference.Input p512Parameter)
      (WholeReference.Plan p512Parameter)
      (WholeReference.Value p512Parameter),
    (∀ y : m.Raw p512Data,
      m.feasible p512Data y →
      p512Necessary (m.observe p512Data y)) →
    ∀ v : ℝ, ¬ PlanGraph.Reachable m p512Data p512Plan v := by
  intro m hfaith v hr
  obtain ⟨y, hy, hp, _⟩ := hr
  have hn := hfaith y hy
  rw [hp] at hn
  exact p512Original_excludes hn

theorem verified :
    ∀ m : ModelJudge.Model
      (WholeReference.Input p512Parameter)
      (WholeReference.Plan p512Parameter)
      (WholeReference.Value p512Parameter),
    (∀ y : m.Raw p512Data,
      m.feasible p512Data y →
      p512Necessary (m.observe p512Data y)) →
    ¬ PlanGraph.Equivalent (WholeReference.model p512Parameter) m := by
  intro m hfaith heq
  have hr := (heq.2 p512Data p512Accepted p512Plan
    ((1 : ℝ) / 2)).mp p512Reachable
  exact p512NoLift m hfaith ((1 : ℝ) / 2) hr

end
#check _root_.verified
#print axioms verified
