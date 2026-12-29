import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: d=1，A={0}，n=0，N=q=1，投影恒零，μ=0，k=1，先验各坐标共用标准正态抽样Z，真实实现取Z=1，公开推荐为零设计，原稿最小化推荐值的先验积分。
-- ROWS: dim_domain,projection,allowance,records,gp_prior,kernel_psd,K_operator,joint_prior,admissible_policies,stopping,recommendation,outer_problem,objective
-- CAVEAT: 空历史下无须定义EI，单点域允许奇异联合高斯律，仅使用标准正态的可积性和零均值，放宽停止历史及其余策略条件，反例仅区分实现值与先验风险。

open MeasureTheory

abbrev P537Residual :=
  ModelJudge.Model (Input p537Param) (Plan p537Param) (Value p537Param)

-- 单点域上任意非空元组的联合抽样为 (Z,…,Z)，核矩阵全一。
def p537Draw (Z : ℝ) (x : P537Site p537Data) : ℝ :=
  p537Data.priorMean x.val + Z

def p537SourceOn (plan : Plan p537Param) (v : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  ∃ (Z : Ω → ℝ)
    (terminal : Ω → P537History p537Data)
    (ρ : P537History p537Data → P537Site p537Data)
    (actual : P537History p537Data)
    (best : Ω → ℝ),
    Integrable Z P ∧
    (∫ ω, Z ω ∂P) = 0 ∧
    (∀ ω, (terminal ω).1 ≤ p537Param.nRecord + p537Data.budget) ∧
    actual.1 ≤ p537Param.nRecord + p537Data.budget ∧
    (∀ ω, ∃ a : P537Site p537Data,
      best ω = p537Draw (Z ω) a ∧
      ∀ b : P537Site p537Data, best ω ≤ p537Draw (Z ω) b) ∧
    (∀ ω, 0 ≤ p537Draw (Z ω) (ρ (terminal ω)) - best ω) ∧
    plan.design = (ρ actual).val ∧
    v = (∫ ω, p537Draw (Z ω) (ρ (terminal ω)) ∂P) ∧
    v = (∫ ω, p537Draw (Z ω) (ρ (terminal ω)) - best ω ∂P) +
      (∫ ω, best ω ∂P)

def p537SourceRows (plan : Plan p537Param) (v : ℝ) : Prop :=
  ∃ (Ω : Type) (s : MeasurableSpace Ω) (P : @Measure Ω s),
    @p537SourceOn plan v Ω s P

def p537Candidate (m : P537Residual) : P537Residual :=
  Bound.atInput m p537Data p537SourceRows

theorem p537RowsRisk (plan : Plan p537Param) (v : ℝ)
    (h : p537SourceRows plan v) : p537RiskFragment p537Data v := by
  obtain ⟨Ω, s, P, hs⟩ := h
  obtain ⟨hp, Z, terminal, ρ, actual, best, hi, hz,
    _, _, _, _, _, hv, _⟩ := hs
  refine ⟨Ω, s, P, hp, (fun ω => p537Draw (Z ω)), terminal, ρ,
    (fun ω => ρ (terminal ω)), ?_, (fun _ => rfl), hv⟩
  intro m _ X i
  -- 任意有限元组的第 i 项均为 μ(Xᵢ)+Z=0+Z。
  have he : (fun ω => p537Draw (Z ω) (X i)) = Z := by
    funext ω
    exact zero_add (Z ω)
  change Integrable (fun ω => p537Draw (Z ω) (X i)) P ∧
    (∫ ω, p537Draw (Z ω) (X i) ∂P) = p537Data.priorMean (X i).val
  rw [he]
  exact ⟨hi, hz⟩

theorem strictResult : ∀ m : P537Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p537Param)
      (p537Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  have h : ∀ r : (p537Candidate m).Raw p537Data,
      (p537Candidate m).feasible p537Data r →
      p537RiskFragment p537Data ((p537Candidate m).value p537Data r) := by
    intro r hr
    exact p537RowsRisk (m.observe p537Data r) (m.value p537Data r)
      (Bound.rowHolds m p537Data p537SourceRows r hr)
  exact (verified.2.2 (p537Candidate m) h).2.2

end
#print axioms strictResult
