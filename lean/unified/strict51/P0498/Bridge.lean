import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: T、d、个人信息空间、D∞分别对应参数的periods、dim、Context、cap；π诱导公开Plan，原稿对允许策略的期望实收总和取上确界，参考对oracle减predicted的密度加权期望取最小值。
-- ROWS: f_obj,f_Jstar,f_piAdm,f_piDomain,f_piApply,f_explore,f_mean,f_B,f_mu,f_Q,f_Delta,f_DeltaMean
-- CAVEAT: 采用一般特征域，保留任意完整原稿解释及隐藏变量，仅固定冻结稿的最大化方向；方向差异对全部参数成立，无需选择种子律或补定未注明的算子。

open SourceKernel ModelJudge

abbrev Original498 (p : Parameter) :=
  ModelJudge.Model (WholeReference.Input p) (WholeReference.Plan p)
    (WholeReference.Value p)

def yourCandidate (p : Parameter) (m : Original498 p) : Original498 p :=
  { m with sense := indexedSheet.sense }

theorem strictResult : ∀ (p : Parameter) (m : Original498 p),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p) (yourCandidate p m) := by
  intro p m
  apply PlanGraph.Strict.refuted_iff.mpr
  exact verified.1 p (yourCandidate p m) rfl

end
#print axioms strictResult
