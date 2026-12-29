import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: Ω、I、R分别取两情景、单行程、单路线，x、y、a、b、z对应公开布尔方案；将参考衔接费映射为任意固定公共表c，F11按五项求g，F12按各半概率求精确总费用。
-- ROWS: F01,F02,F03,F04,F05,F06,F07,F08,F09,F10,F11,F12
-- CAVEAT: 反例针对整个参考接受域；原稿未给出情景价格到公共价格的映射，故量化所有公共表。两情景均相关，无须决定域外覆盖；共同费用域上的等价性不受此反例影响。

abbrev P15Residual :=
  ModelJudge.Model (Input p15Two) (Plan p15Two) (Value p15Two)

def p15SourceInput (c : P15Price p15Two) : Input p15Two :=
  { p15DifferentPrices with linkCost := fun _ => c }

theorem p15SourceAccepted (c : P15Price p15Two) :
    (p15Math p15Two (fun d => d.belongs) (fun _ => c)).accepts
      (p15SourceInput c) := by
  refine ⟨?_, p15DifferentAccepted.2, ?_⟩
  · intro s
    change (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 ≤ 1
    norm_num
  · intro i
    exact le_refl (0 : ℝ)

theorem p15SourcePrice (c : P15Price p15Two) :
    p15PriceAgreement (p15SourceInput c) c := by
  intro s r t _
  rfl

-- 全部行程均相关，故以实际关联表补全不改变任何已声明的集合。
-- p15Lift 保留操作域、F01至F10及逐情景的F11，隐藏费用由F12计入公开值。
def p15SourceRows (c : P15Price p15Two)
    (q : Plan p15Two) (v : Value p15Two) : Prop :=
  ∃ g : S p15Two → ℝ,
    p15Lift (p15SourceInput c) (p15SourceInput c).belongs c q g ∧
    v = p15Total (p15SourceInput c) q g

def p15Candidate (m : P15Residual) (c : P15Price p15Two) :
    P15Residual :=
  Bound.atInput m p15DifferentPrices (p15SourceRows c)

-- 输入映射只替换衔接价格。F11显式读取公共表c，其余四组费用、
-- 操作掩码及F12的提前费用和概率均与参考输入逐项相同。
theorem p15CandidateCosts (m : P15Residual) (c : P15Price p15Two) :
    p15CostFragment (p15Candidate m c) := by
  refine ⟨c, ?_⟩
  intro w hw
  obtain ⟨g, hg, hv⟩ :=
    Bound.rowHolds m p15DifferentPrices (p15SourceRows c) w hw
  refine ⟨g, ?_, ?_⟩
  · intro s
    exact hg.2.2 s
  · exact hv

-- 两个方案分别只在第一、第二情景启用唯一衔接。
-- 公共表下两者均为c₀₀/2，参考费用分别为0和1，故无法同时提升。
theorem strictResult : ∀ (m : P15Residual) (c : P15Price p15Two),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p15Two)
      (p15Candidate m c) := by
  intro m c
  apply PlanGraph.Strict.refuted_iff.mpr
  exact p15InterfaceObstruction (p15Candidate m c) (p15CandidateCosts m c)

end
#print axioms strictResult
