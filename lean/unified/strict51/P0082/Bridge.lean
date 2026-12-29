import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 两阶段对应 par82 的下标零和一，联合分布为 law82，首期策略为常数，次期策略为信息的可测函数，按 data82 求路径费用并最小化其联合期望。
-- ROWS: f_dims,f_hist,f_meas,f_int,f_range,f_res,f_link,f_Ydef,f_recur,f_compact,f_Z,f_integ,f_adm,f_exist,f_obj
-- CAVEAT: 次期信息取可数原子，历史函数在支持外可补零；可达性未另定义，本例任意过去均可延续，零策略可采纳，反例仅涉及参考允许的单侧无穷，不涉及抽样树。
open MeasureTheory
open scoped BigOperators ENNReal

abbrev Residual82 :=
  ModelJudge.Model (Input par82) (Plan par82) (Value par82)

def historyPlan82 (u : ℝ) (v : ℝ → ℝ) : Plan par82 where
  action := fun t ω _ => if t = 0 then u else v (ω 1 0)

def sourceCost82 (u : ℝ) (v : ℝ → ℝ) (ω : World82) : ℝ :=
  ∑ t : T par82, ∑ i : Fin (par82.decision t),
    data82.cost t (past (p := par82) t ω) i *
      (historyPlan82 u v).action t (past (p := par82) t ω) i

theorem expandCost82 (u : ℝ) (v : ℝ → ℝ) (ω : World82) :
    sourceCost82 u v ω = 0 * u + |ω 1 0| * v (ω 1 0) := by
  change
    (∑ t : Fin 2, ∑ _i : Fin 1,
      (if t = 0 then (0 : ℝ) else |past (p := par82) t ω t 0|) *
      (if t = 0 then u else v (past (p := par82) t ω 1 0))) =
      0 * u + |ω 1 0| * v (ω 1 0)
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp [Fin.sum_univ_two, Fin.sum_univ_one, past, hn]

-- 先在实数中计算原稿期望，再将结果嵌入参考的扩展实数值域。
def sourceMean82 (u : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ ω : World82, sourceCost82 u v ω ∂data82.law

def sourceRows82 (x : Plan par82) (w : Value par82) : Prop :=
  ∃ (u : ℝ) (v : ℝ → ℝ),
    Measurable v ∧
    (∀ᵐ ω : World82 ∂data82.law, ∀ t : T par82,
      (historyPlan82 u v).action t (past (p := par82) t ω) =
        x.action t (past (p := par82) t ω)) ∧
    (∫⁻ ω : World82, ENNReal.ofReal |sourceCost82 u v ω|
      ∂data82.law) < ⊤ ∧
    w = (sourceMean82 u v : EReal)

-- 分别取两期唯一分量，历史截断保留次期当前坐标。
theorem sourceNecessary82 (x : Plan par82) (w : Value par82)
    (h : sourceRows82 x w) : fragment82 x := by
  obtain ⟨u, v, hv, ha, hi, _⟩ := h
  refine ⟨u, v, hv, ?_, ?_⟩
  · change ∀ᵐ ω : World82 ∂law82, ∀ t : T par82,
      (historyPlan82 u v).action t (past (p := par82) t ω) =
        x.action t (past (p := par82) t ω) at ha
    refine ha.mono ?_
    intro ω hω
    constructor
    · have he := congrFun (hω 0) 0
      simpa only [historyPlan82, if_pos rfl] using he
    · have he := congrFun (hω 1) 0
      have hn : (1 : T par82) ≠ 0 := by decide
      simp only [historyPlan82, if_neg hn] at he
      have hp : past (p := par82) 1 ω 1 0 = ω 1 0 := by
        simp [past]
      rw [hp] at he
      exact he
  · simp only [expandCost82] at hi
    exact hi

-- 零策略满足业务规则，路径费用恒零，绝对积分与实值期望均为零。
theorem sourceZero82 :
    feasiblePolicy data82 (plan82 0) ∧
    (∀ t : T par82, ∀ ω : World82, (plan82 0).action t ω ∈ box82) ∧
    sourceRows82 (plan82 0) (0 : EReal) := by
  refine ⟨zero_witness82.1, zero_witness82.2.1,
    0, fun _ => 0, measurable_const, ?_, ?_, ?_⟩
  · apply Filter.eventually_of_forall
    intro ω t
    funext i
    simp [historyPlan82, plan82]
  · simp [expandCost82]
  · simp [sourceMean82, expandCost82]

def yourCandidate (m : Residual82) : Residual82 :=
  Bound.atInput m data82 sourceRows82

-- 常值一策略的每个原子贡献一，正部积分无穷而负部为零。
-- 原稿绝对可积行排除所有同公开策略的提升，与剩余行的解释无关。
theorem strictResult : ∀ m : Residual82,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par82) (yourCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply (verified.2.2.2 (yourCandidate m) ?_).2
  intro r hr
  exact sourceNecessary82 (m.observe data82 r) (m.value data82 r)
    (Bound.rowHolds m data82 sourceRows82 r hr)

end
#print axioms strictResult
