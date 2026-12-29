import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: N=M=K=T=r₁=1，β=1/2，ρ=0，a=1，d=τ=0 对应 input431；x=1、y=0 投影为 appointment431 0，s=0，η₀=-1、γ₀¹=1，原稿目标为 2η₀-1+2γ₀¹=-1。
-- ROWS: data_restrictions,assignment,schedule,selected_service,delay_bounds,delay_risk,overtime_bounds,information_timing,objective,beta_boundary
-- CAVEAT: 单预约的延迟指标为空，单情景自动满足信息定时；β<1，不涉及奇异边界的扩展实数解释，其余输入的决策与目标由任意模型补全。

open SourceKernel ModelJudge

def yourCandidate (m : Candidate431) : Candidate431 where
  Raw := fun d => Sum Literal431 (m.Raw d)
  accepts := WholeReference.accept
  feasible := fun d =>
    Sum.elim
      (fun w : Literal431 => d = input431 ∧ literalFeasible431 w)
      (fun x : m.Raw d => d ≠ input431 ∧ m.feasible d x)
  observe := fun d =>
    Sum.elim literalObserve431 (m.observe d)
  value := fun d =>
    Sum.elim literalValue431 (m.value d)
  sense := indexedSheet.sense

theorem preservesSource431 (m : Candidate431) :
    preservesLiteral431 (yourCandidate m) := by
  intro w hw
  exact ⟨Sum.inl w, ⟨rfl, hw⟩, rfl, rfl⟩

theorem sourceWitness431 (m : Candidate431) :
    PlanGraph.Reachable (yourCandidate m) input431
      (appointment431 0) (-1) := by
  let w : Literal431 := ⟨1, 0, 0, -1, 1⟩
  -- 单元素行列和均为一，整数时刻为零，所选服务为零乘一。
  -- 加班比较记录一分别不低于时域终点一、阈值负一及时刻与服务之和零。
  have hw : literalFeasible431 w := by
    norm_num [literalFeasible431, w, input431]
  obtain ⟨z, hz, hp, hv⟩ := preservesSource431 m w hw
  refine ⟨z, hz, hp, hv.trans ?_⟩
  -- 原稿阈值系数为 1/(1-1/2)=2，单情景求和系数为 1/(1·1/2)=2。
  norm_num [literalValue431, w, input431, size431]

theorem sourceSeparation431 (m : Candidate431) :
    ¬ PlanGraph.Equivalent (WholeReference.model size431)
      (yourCandidate m) := by
  intro h
  have hr := (h.2 input431 accepted431.1
    (appointment431 0) (-1)).mpr (sourceWitness431 m)
  -- 参考阈值系数为 1-1/(1/2)=-1。
  -- 参考目标等于 (γ₀¹-η₀)+(γ₀¹-1)，两项由加班下界保证非负。
  have hn := (referenceGraph431 0 (by decide) (-1)).mp hr
  norm_num at hn

theorem strictResult : ∀ m : Candidate431,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model size431)
      (yourCandidate m) := by
  intro m
  exact PlanGraph.Strict.refuted_iff.mpr (sourceSeparation431 m)

end
#print axioms strictResult
