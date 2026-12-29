import WholeReference
import PlanGraph
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: def_tau, def_L, def_u, def_W, def_Wm, init_term, admissible, def_Pi, def_v
-- CLAIM: 取 r=1、R=4、两成本均为1、故障率与恢复率各为1和2。
-- 两初态均立即停止，L₀=1，q=0。参考模型接受该输入，合同可行，运行初态利润为1。
-- 对任何满足下述原式必要片段的模型，该公开合同在任何目标值下均不可达，故整图不等价。
-- LINK: def_u 明确计入 L₀，全努力时保留补偿为零。def_tau 在立即停止时给出 τ=min(0,τX)。
-- def_W 和 init_term 的冻结公式均写 t≥τ 时 W_t=0，同时 init_term 要求 W₀=W₀₋=u。
-- 保留这些公式的端点规定，不把 ≥ 改成 >，也不删去初始支付。隐藏的抽签停时和承诺均作存在量化。
-- 公开输入使用立即停止的真实特例。停止区间只有零时刻，两个历史分别对应两个初态，
-- 停止律为给定初态的点质量，时间积分为零，支付积分为初始金额，终止收入取当时状态。
-- 可在停止后将支付和解约概率常值延拓。一般分离引理也适用于保留其他历史和停止规则的参数。
-- 仅使用原模型的必要片段，不要求补全其余随机过程或选择独立的起始前状态。

open scoped Classical ENNReal

noncomputable def p511EffortTransfer {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (x : WholeReference.Plan p) (b : Prop) : ℝ :=
  d.transfer
    (d.stoppedLaw b
      (fun h => if d.up h then d.breakSlow else d.repairFast)
      x.stop x.termination)
    d.discount x.payment

-- z 表示公开停止规则中的立即停止规则。
-- 这里只抽取两个初态下全努力收益、初始承诺及终止条件在零时刻的必要等式。
def p511FrozenFragment {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (z : p.Stop) (x : WholeReference.Plan p) : Prop :=
  ∀ b : Prop, ∃ (u w wm : ℝ) (tauX tau : ℝ≥0∞),
    (x.stop = z → tau = min 0 tauX) ∧
    u = p511EffortTransfer d x b ∧
    w = wm ∧
    wm = u ∧
    (tau ≤ 0 → w = 0)

theorem p511InitialTransferZero {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (z : p.Stop) (x : WholeReference.Plan p)
    (hz : x.stop = z) (hf : p511FrozenFragment d z x) (b : Prop) :
    p511EffortTransfer d x b = 0 := by
  obtain ⟨u, w, wm, tauX, tau, ht, hu, hw, hm, he⟩ := hf b
  have hzero : tau ≤ 0 := by
    calc
      tau = min 0 tauX := ht hz
      _ ≤ 0 := min_le_left _ _
  calc
    p511EffortTransfer d x b = u := hu.symm
    _ = wm := hm.symm
    _ = w := hw.symm
    _ = 0 := he hzero

theorem p511Separation {p : WholeReference.Parameter}
    (d : WholeReference.Input p) (z : p.Stop) (x : WholeReference.Plan p)
    (b : Prop)
    (ha : (WholeReference.model p).accepts d)
    (hx : (WholeReference.model p).feasible d x)
    (hz : x.stop = z)
    (hp : p511EffortTransfer d x b ≠ 0)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (hfaith : ∀ y : m.Raw d, m.feasible d y →
      p511FrozenFragment d z (m.observe d y)) :
    (∀ v : ℝ, ¬ PlanGraph.Reachable m d x v) ∧
    ¬ PlanGraph.Equivalent (WholeReference.model p) m := by
  have hn : ∀ v : ℝ, ¬ PlanGraph.Reachable m d x v := by
    intro v
    rintro ⟨y, hy, hobs, _⟩
    have hfrag := hfaith y hy
    rw [hobs] at hfrag
    exact hp (p511InitialTransferZero d z x hz hfrag b)
  refine ⟨hn, ?_⟩
  exact PlanGraph.refOnly (a := WholeReference.model p) (b := m)
    d x ha hx (hn ((WholeReference.model p).value d x))

def p511Parameter : WholeReference.Parameter where
  History := Prop
  Stop := Unit
  Law := Prop

-- 在单点时间区间上，任意依赖已观察初态的函数均适应且左连续，
-- 可取零连续密度、零正时刻跳款，并以其初始值作为累计支付的起点。
noncomputable def p511Input : WholeReference.Input p511Parameter where
  initialUp := True
  up := fun b => b
  discount := 1
  revenue := 4
  costUp := 1
  costDown := 1
  breakSlow := 1
  breakFast := 2
  repairSlow := 1
  repairFast := 2
  precedes := fun a b => a = b
  predictable := fun _ => True
  adapted := fun _ => True
  leftContinuous := fun _ => True
  jumpsAndDensity := fun _ => True
  stoppingTime := fun _ => True
  stoppedLaw := fun b _ _ _ => b
  flow := fun _ _ _ => 0
  transfer := fun b _ L => L b
  terminal := fun b _ vu vd => if b then vu else vd
  futureTransfer := fun _ _ _ _ => 0
  almostSureThroughStop := fun b Q => Q b

noncomputable def p511Plan : WholeReference.Plan p511Parameter where
  payment := fun _ => 1
  termination := fun _ => 0
  stop := ()

theorem p511Accepted :
    (WholeReference.model p511Parameter).accepts p511Input := by
  norm_num [WholeReference.model, p511Input]

theorem p511Feasible :
    (WholeReference.model p511Parameter).feasible p511Input p511Plan := by
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro b
    exact ⟨zero_le_one, le_rfl, zero_le_one, fun _ _ => le_rfl⟩
  · intro b v hv
    change (1 : ℝ) ≥ 1 + 0
    norm_num
  · intro b
    change (0 : ℝ) ≥ 0
    exact le_rfl

theorem p511Profit :
    (WholeReference.model p511Parameter).value p511Input p511Plan = 1 := by
  change (0 : ℝ) - 1 +
    (@ite ℝ True (Classical.propDecidable True)
      (((4 / 1) * (1 + 1)) / ((1 + 2) + 1))
      (((4 / 1) * 1) / ((1 + 2) + 1))) = 1
  norm_num

theorem verified :
    (WholeReference.model p511Parameter).accepts p511Input ∧
    (WholeReference.model p511Parameter).feasible p511Input p511Plan ∧
    (WholeReference.model p511Parameter).value p511Input p511Plan = 1 ∧
    PlanGraph.Reachable (WholeReference.model p511Parameter)
      p511Input p511Plan 1 ∧
    ∀ m : ModelJudge.Model (WholeReference.Input p511Parameter)
        (WholeReference.Plan p511Parameter) (WholeReference.Value p511Parameter),
      (∀ y : m.Raw p511Input, m.feasible p511Input y →
        p511FrozenFragment p511Input () (m.observe p511Input y)) →
      (∀ v : ℝ, ¬ PlanGraph.Reachable m p511Input p511Plan v) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model p511Parameter) m := by
  refine ⟨p511Accepted, p511Feasible, p511Profit,
    ⟨p511Plan, p511Feasible, rfl, p511Profit⟩, ?_⟩
  intro m hfaith
  have hp : p511EffortTransfer p511Input p511Plan True ≠ 0 := by
    change (1 : ℝ) ≠ 0
    exact one_ne_zero
  exact p511Separation p511Input () p511Plan True
    p511Accepted p511Feasible rfl hp m hfaith
#check _root_.verified
#print axioms verified
