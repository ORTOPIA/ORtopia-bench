import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 单车单期取 p497Data，容器 0 的容量与观测空间均为 1；v 为公开访问位之和，σ A 为时期 1 根 (0,A) 的存活概率。零误差下需求恰为 1，空路线两期满溢概率为 0、1，最小化费用为 0+2+0=2。
-- ROWS: inp_data,inp_law,def_v,def_Rt,def_p0,def_sg0,def_rho,def_trp,def_p,obj
-- CAVEAT: 一般输入域允许空日程；原稿未规定重合根的赋值合并规则，按实数空间索引保留两条等式。反例不涉及每天必访子域，其余行、隐藏变量及目标均由任意剩余模型保留。

def p497RootRows (x : Plan p497Par) (_cost : ℝ) : Prop :=
  ∃ (v p₀ : ℝ) (σ : ℝ → ℝ),
    v = (∑ k, WholeReference.bit (x.visit k 0 0)) ∧
    p₀ = (if p497Data.observed 0 ≤ 0 then 1 else 0) ∧
    (v = 1 → σ (WholeReference.level x 0 0) = 1) ∧
    (v = 0 → σ (p497Data.size 0) = p₀ ∧
      σ (p497Data.observed 0) = 1 - p₀)

abbrev P497Residual :=
  ModelJudge.Model (Input p497Par) (Plan p497Par) ℝ

def p497Candidate (m : P497Residual) : P497Residual :=
  Bound.atInput m p497Data p497RootRows

theorem p497RootNecessary (m : P497Residual)
    (w : (p497Candidate m).Raw p497Data)
    (hw : (p497Candidate m).feasible p497Data w) :
    p497InitialFragment p497Data 0
      (∑ k, WholeReference.bit
        (((p497Candidate m).observe p497Data w).visit k 0 0)) := by
  obtain ⟨v, p₀, σ, hv, hp, _, hs⟩ :=
    Bound.rowHolds m p497Data p497RootRows w hw
  refine ⟨p₀, σ, hp, ?_⟩
  intro hzero
  exact hs (hv.trans hzero)

theorem strictResult : ∀ m : P497Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p497Par)
      (p497Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  exact verified.2.2.2.2.2 (p497Candidate m) (p497RootNecessary m)

end
#print axioms strictResult
