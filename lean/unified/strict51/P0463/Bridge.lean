import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 单库单站单客户单结果对应 p463Data，权重与需求均为一，容量为二和一，概率水平为一；选择前固定独立系数三，二元选择支集为公开方案，无向边逐树去重后按单位边费求和最小化。
-- ROWS: in_Omega,def_W,def_Prob_fin,def_mu,def_muCp,def_pi,def_SReta,def_theta,def_T,def_T_identity,def_custT,def_edgeT,def_cT,def_a,in_muReq,def_muTot,def_muStar,def_K,def_kStar,def_muBar,in_bound_ok,def_QBar,in_denom,in_timing,con_xdom,con_cover,con_count,obj
-- CAVEAT: 原稿未指定独立系数与需求均值的关系，此处固定为三，仅反驳该合法补全；取一时同一配送方案仍可行，空附属树也须保留在公开选择中。
open scoped BigOperators

abbrev P463Residual :=
  ModelJudge.Model (Input p463Param) (Plan p463Param) ℝ

def p463SourceRows (a : Plan p463Param) (v : ℝ) : Prop :=
  ∃ x : AgreedTourCount.Tree p463Param → ℕ,
    (∀ t ∈ p463Both, x t = 0 ∨ x t = 1) ∧
    p463Both.filter (fun t => x t = 1) = a ∧
    (∀ i : AgreedTourCount.C p463Param,
      (∑ t ∈ p463Both, AgreedTourCount.visits t i * x t) = 1) ∧
    (∃ q : ℝ, AgreedTourCount.scan p463Data q ∧
      (AgreedTourCount.theta p463Data : ℝ) * q ≠ 0 ∧
      ⌈(∑ _i : AgreedTourCount.C p463Param, (3 : ℝ)) /
        ((AgreedTourCount.theta p463Data : ℝ) * q)⌉ ≤
        ((∑ t ∈ p463Both, x t) : ℤ)) ∧
    v = ∑ t ∈ p463Both, AgreedTourCount.treeCost p463Data t * (x t : ℝ)

-- 唯一卫星必须访问一次，唯一非空无重复客户序列为单客户序列。
-- 因此附属集合只能为空或含这一条路线，两棵树分别使用一条和两条无向边。
-- 需求恰等于第二级容量，概率为一，搜索在零步成功，界为一。
def p463Candidate (m : P463Residual) : P463Residual :=
  Bound.atInput m p463Data p463SourceRows

theorem p463SourceProjection (a : Plan p463Param) (v : ℝ)
    (h : p463SourceRows a v) :
    p463Rows p463Data (fun _ => 3) p463Both a := by
  obtain ⟨x, hx, ha, _, ⟨q, hs, hd, hn⟩, _⟩ := h
  have he : q = 1 := p463ScanUnique hs p463Scan
  subst q
  -- 供给上限为二，分母为二，独立系数之和为三，上取整为二。
  change p463Minimum p463Data (fun _ => 3) 1 ≤
    ((∑ t ∈ p463Both, x t) : ℤ) at hn
  rw [p463MinValues.2] at hn
  exact ⟨x, hx, ha, 1, 2, p463Scan, hd, p463MinValues.2.symm, hn⟩

theorem strictResult : ∀ m : P463Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p463Param)
      (p463Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply p463Exclusion (fun _ => 3) (by norm_num)
  intro x hx
  exact ⟨p463Both, p463SourceProjection _ _
    (Bound.rowHolds m p463Data p463SourceRows x hx)⟩

end
#print axioms strictResult
