import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 库存一、两分量、折现率与价格尺度及形状和率均为一、权重各半对应 p491Data；公开策略在零成交零暴露处取反馈初价，购买率为指数需求，参考恒零价的折现收入正负部均为零。
-- ROWS: in_K,in_x0,in_alpha,in_a0,in_b0,in_w0,in_F,in_rho,in_r,in_combo,in_eqcomp,def_q,def_qbase,def_law,def_z0,def_Pi,con_pi,def_pt,def_Tj,def_nt,def_xt,def_tau0,def_ut,def_bt,def_zt,def_Jpi,obj
-- CAVEAT: 仅取有限正到达率下泊松路径几乎必然满足的局部有限性及单件库存首次成交前的必要行；保留原稿状态恒定原句，无成交时下确界为正无穷，其余算子、隐藏变量及最大化收益由任意剩余模型补全。

abbrev P491Residual :=
  ModelJudge.Model (WholeReference.Input p491Parameter)
    (WholeReference.Plan p491Parameter) (WholeReference.Value p491Parameter)

def p491SourceRows (plan : WholeReference.Plan p491Parameter)
    (_value : WholeReference.Value p491Parameter) : Prop :=
  ∃ (arrivals sales : Set ℝ) (first stop : EReal)
    (stock : ℝ → ℕ) (z : ℝ → P491State)
    (policy : P491State → ℝ) (price exposure : ℝ → ℝ),
    (arrivals ∩ Set.Ioc (0 : ℝ) 1).Finite ∧
    sales ⊆ arrivals ∧
    first = sInf {v : EReal | ∃ s ∈ sales, 0 < s ∧ v = (s : EReal)} ∧
    (∀ t : ℝ, 0 ≤ t → stock t = 0 →
      ∃ s ∈ sales, 0 < s ∧ s ≤ t) ∧
    stop = sInf {v : EReal | ∃ t : ℝ, 0 ≤ t ∧ stock t = 0 ∧
      v = (t : EReal)} ∧
    policy p491Initial = plan ⟨0, by decide⟩
      ⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ ∧
    (∀ t : ℝ, 0 ≤ t → (t : EReal) < first → z t = p491Initial) ∧
    (∀ t : ℝ, 0 ≤ t → (t : EReal) < stop →
      price t = policy (z t)) ∧
    (∀ t u : ℝ, 0 ≤ t → (u : EReal) = min (t : EReal) stop →
      exposure t = ∫ v in (0 : ℝ)..u,
        (if 0 ≤ price v then Real.exp (-price v / (1 : ℝ)) else 1)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ k : Fin 2,
      (z t).2.2.1 k = p491Data.rate k + exposure t)

noncomputable def p491Candidate (m : P491Residual) : P491Residual :=
  Bound.atInput m p491Data p491SourceRows

theorem p491RowsToFragment
    (plan : WholeReference.Plan p491Parameter)
    (value : WholeReference.Value p491Parameter)
    (h : p491SourceRows plan value) : P491FrozenFragment := by
  classical
  obtain ⟨arrivals, sales, first, stop, stock, z, policy, price, exposure,
    hfin, hsale, hfirst, hempty, hstop, _, hz, hp, hu, hb⟩ := h
  -- 单件库存售罄意味着已有正时刻成交，故首次成交下确界不晚于售罄。
  have hle : first ≤ stop := by
    rw [hstop]
    apply le_sInf
    rintro v ⟨t, ht, hx, rfl⟩
    obtain ⟨s, hs, hpos, hst⟩ := hempty t ht hx
    rw [hfirst]
    have hm : (s : EReal) ∈
        {v : EReal | ∃ r ∈ sales, 0 < r ∧ v = (r : EReal)} :=
      ⟨s, hs, hpos, rfl⟩
    exact le_trans (sInf_le hm) (by exact_mod_cast hst)
  -- 把有限时间窗内的到达集合转换为片段采用的有限记录。
  refine ⟨hfin.toFinset, sales, first, z, policy, price, exposure,
    ?_, ?_, hfirst, ?_⟩
  · intro s hs
    exact (hfin.mem_toFinset.mp hs).2
  · intro s hs hpos hupper
    exact hfin.mem_toFinset.mpr ⟨hsale hs, hpos, hupper⟩
  · intro t ht htf
    have hts := lt_of_lt_of_le htf hle
    refine ⟨hz t ht htf, hp t ht hts, ?_, hb t ht⟩
    -- 售罄前截断上限为 t，尺度一的基准购买率逐点等于参考需求。
    rw [hu t t ht (min_eq_left hts.le).symm]
    apply intervalIntegral.integral_congr
    intro v _
    exact (p491BaselineDemand (price v)).symm

theorem strictResult : ∀ m : P491Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p491Parameter)
      (p491Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply (verified.2.2.2.2.2 (p491Candidate m) ?_).2
  intro x hx
  exact p491RowsToFragment (m.observe p491Data x) (m.value p491Data x)
    (Bound.rowHolds m p491Data p491SourceRows x hx)

end
#print axioms strictResult
