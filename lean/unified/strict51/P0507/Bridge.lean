import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 有限分支取参考单类输入，N=1，qhat=2，λ=μ=2，γ=θ=0，h=2，p=α=1；R=1，z₁=1，ρᴺ=1，λ₁ᴺ=2；全状态策略取 min(1,q)，截停折现成本上确界为11/4。扩散分支以公开 share 对应 z，反求原始正到达率。
-- ROWS: m_dom,lam_pos,mu_pos,R_def,z_def,z_restr,z_scale_inv,rhoN_def,lamN_def,lamN_pos,A_def,PiN_def,piN_dom,chain_def,cN_def,JN_def
-- CAVEAT: 严守符号表 z∈(0,1)^m，证明参考接受而原稿无法提升的输入域差异。有限队列是参考独立公开分支，不替代扩散主目标。共同合法输入上输入提升保持残余方案图，放宽份额上端点后本反例失效。

open scoped BigOperators

abbrev P507Model := ModelJudge.Model
  (WholeReference.Input p507Parameter)
  (WholeReference.Plan p507Parameter)
  (WholeReference.Value p507Parameter)

-- 原稿输入的工作负荷坐标。严格声明域由类型保证，份额定义及
-- 对任意正缩放因子的恒等式均在输入层核验。
structure P507Shares (n : ℕ) (lam mu : Fin n → ℝ) where
  total : ℝ
  z : Fin n → Set.Ioo (0 : ℝ) 1
  lam_pos : ∀ i, 0 < lam i
  mu_pos : ∀ i, 0 < mu i
  total_pos : 0 < total
  total_def : total = ∑ j : Fin n, lam j / mu j
  share_def : ∀ i, (z i : ℝ) = (lam i / mu i) / total
  normalized : (∑ i : Fin n, (z i : ℝ)) = 1
  scale_inv : ∀ k : ℝ, 0 < k → ∀ i,
    (k * lam i / mu i) / (∑ j : Fin n, k * lam j / mu j) =
      (z i : ℝ)

-- 有限分支保留原始 λ、μ、N、θ。λᴺ 是派生量，
-- 不将标定分支中的原始 λ 无条件等同于重载序列到达率。
structure P507FiniteInput {n : ℕ} (d : Queue.Data n) where
  shares : P507Shares n d.lambda d.mu
  rhoN : ℝ
  lamN : Fin n → ℝ
  rho_def : rhoN = 1 - d.theta / Real.sqrt d.servers
  arrival_def : ∀ i,
    lamN i =
      ((d.servers : ℝ) - d.theta * Real.sqrt d.servers) *
        (shares.z i : ℝ) * d.mu i ∧
    lamN i =
      rhoN * (d.servers : ℝ) * (shares.z i : ℝ) * d.mu i
  arrival_pos : (∀ i, 0 < lamN i) ↔ d.theta < Real.sqrt d.servers

-- 扩散公开数据没有 λ 坐标，故以存在的原始 λ 提升，
-- 并要求由它计算的份额就是公开份额。
structure P507DiffusionInput (p : WholeReference.Parameter)
    (d : Diffusion.Input p) where
  lam : Fin p.nClass → ℝ
  shares : P507Shares p.nClass lam d.mu
  public_share : ∀ i, (shares.z i : ℝ) = d.share i

def p507InputLift (p : WholeReference.Parameter) :
    WholeReference.Input p → Type
  | .inl d => P507DiffusionInput p d
  | .inr d => P507FiniteInput d

-- 输入提升与原始方案并列保存。可行性、观察和目标只作用于
-- 原残余方案，故输入条件没有被添加到任何策略的可行性判据。
def p507LiftModel (p : WholeReference.Parameter)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p)) :
    ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p) where
  Raw := fun d => p507InputLift p d × m.Raw d
  accepts := fun d => Nonempty (p507InputLift p d) ∧ m.accepts d
  feasible := fun d y => m.feasible d y.2
  observe := fun d y => m.observe d y.2
  value := fun d y => m.value d y.2
  sense := indexedSheet.sense

def p507Candidate (m : P507Model) : P507Model :=
  p507LiftModel p507Parameter m

-- 任意类别数下，只要原输入可提升，残余模型的每个公开方案
-- 和每个精确目标值均原样保留，反向也只需遗忘输入见证。
theorem p507CommonGraph (p : WholeReference.Parameter)
    (m : ModelJudge.Model (WholeReference.Input p)
      (WholeReference.Plan p) (WholeReference.Value p))
    (d : WholeReference.Input p) (hd : Nonempty (p507InputLift p d))
    (π : WholeReference.Plan p) (v : WholeReference.Value p) :
    PlanGraph.Reachable (p507LiftModel p m) d π v ↔
      PlanGraph.Reachable m d π v := by
  constructor
  · rintro ⟨y, hf, ho, hv⟩
    exact ⟨y.2, hf, ho, hv⟩
  · rintro ⟨y, hf, ho, hv⟩
    obtain ⟨u⟩ := hd
    exact ⟨(u, y), hf, ho, hv⟩

-- 从原稿的输入结构逐项推出已有片段所需的全部等式和声明域。
theorem p507InputImpliesFragment {n : ℕ} (d : Queue.Data n)
    (u : P507FiniteInput d) : p507FrozenFragment d := by
  refine ⟨u.shares.total, u.rhoN, fun i => (u.shares.z i : ℝ),
    u.lamN, fun i => (u.shares.z i).property, ?_⟩
  exact ⟨u.shares.total_pos, u.shares.total_def, u.shares.share_def,
    ⟨fun i => (u.shares.z i).property.1, u.shares.normalized⟩,
    u.rho_def, u.arrival_def, u.arrival_pos⟩

-- 不依靠策略或目标，直接从 R_def 和 z_def 计算单类份额。
theorem p507SingletonShare (lam mu : Fin 1 → ℝ)
    (s : P507Shares 1 lam mu) : (s.z 0 : ℝ) = 1 := by
  have hr : s.total = lam 0 / mu 0 := by
    rw [s.total_def, Fin.sum_univ_one]
  rw [s.share_def, ← hr]
  exact div_self (ne_of_gt s.total_pos)

theorem p507SingletonImpossible (lam mu : Fin 1 → ℝ)
    (s : P507Shares 1 lam mu) : False := by
  exact (ne_of_lt (s.z 0).property.2) (p507SingletonShare lam mu s)

-- 扩散分支同样没有单类原输入提升。此结论不借用有限队列成本，
-- 也不要求把有限策略解释为扩散反馈策略。
theorem p507DiffusionRejected (m : P507Model)
    (d : Diffusion.Input p507Parameter) :
    ¬ (p507Candidate m).accepts (Sum.inl d) := by
  intro h
  obtain ⟨u⟩ := h.1
  change P507DiffusionInput p507Parameter d at u
  exact p507SingletonImpossible u.lam d.mu u.shares

-- 参考见证的工作负荷等式确实成立。上端点是唯一在此
-- 份额计算中失效的严格不等式，正比例缩放也不改变计算结果。
theorem p507NumericShares :
    p507Workload p507Data 1 1 (fun _ => 1) (fun _ => 2) ∧
    (∀ k : ℝ, 0 < k → ∀ i : Fin 1,
      (k * p507Data.lambda i / p507Data.mu i) /
        (∑ j : Fin 1, k * p507Data.lambda j / p507Data.mu j) =
          1) := by
  refine ⟨p507BoundaryWitness, ?_⟩
  intro k hk i
  rw [Fin.sum_univ_one]
  change (k * 2 / 2) / (k * 2 / 2) = 1
  exact div_self (ne_of_gt
    (div_pos (mul_pos hk (by norm_num)) (by norm_num)))

-- 这是接受域上的分离。即使残余模型接受该数据，原稿输入
-- 仍然不能形成，故无需先假定存在可行决策。
theorem p507DomainSeparation (m : P507Model) :
    (WholeReference.model p507Parameter).accepts p507Input ∧
    ¬ (p507Candidate m).accepts p507Input := by
  refine ⟨p507Accepted, ?_⟩
  intro h
  obtain ⟨u⟩ := h.1
  change P507FiniteInput p507Data at u
  exact p507SingletonImpossible p507Data.lambda p507Data.mu u.shares

-- 同一输入层缺口也使 Raw 为空。参考的公开点仍由全状态
-- 非空闲策略及无限截停上确界给出，未对残余目标作任何限定。
theorem p507WholeSeparation (m : P507Model) :
    ¬ PlanGraph.Equivalent (WholeReference.model p507Parameter)
      (p507Candidate m) := by
  apply verified
  intro y _
  change p507InputLift p507Parameter p507Input × m.Raw p507Input at y
  exact p507InputImpliesFragment p507Data y.1

theorem strictResult : ∀ m : P507Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p507Parameter)
      (p507Candidate m) := by
  intro m
  exact PlanGraph.Strict.refuted_iff.mpr (p507WholeSeparation m)

end
#print axioms strictResult
