import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: hydrogenData 的 sender、receiver 确定线路，p_mn 取发送端编号对应的公开 flow，制氢及两种供电取 consumed、renewable、imported，参考计划五项最小化费用为 4+4+2+4+4=18。
-- ROWS: c_balance,obj
-- CAVEAT: 仅特化到两条互逆线路均存在的合法输入，原稿入流项仍读 p_mn，未规定的非线路位置补零且不参与求和，其余条件和目标由任意剩余模型保留。

abbrev HydrogenResidual :=
  ModelJudge.Model (Input hydrogenSize) (Plan hydrogenSize) (Value hydrogenSize)

def manuscriptFlow (q : Plan hydrogenSize) (m n : N hydrogenSize) : ℝ :=
  if n = hydrogenData.receiver m then q.flow m else 0

def manuscriptBalance (q : Plan hydrogenSize) (_v : Value hydrogenSize) : Prop :=
  ∀ m : N hydrogenSize,
    (∑ n in hydrogenOutgoing m, manuscriptFlow q m n) + q.consumed m =
      (∑ n in hydrogenIncoming m, manuscriptFlow q m n) +
        q.renewable m + q.imported m

def yourCandidate (m : HydrogenResidual) : HydrogenResidual :=
  Bound.atInput m hydrogenData manuscriptBalance

theorem manuscriptFlowProjection (q : Plan hydrogenSize) (l : L hydrogenSize) :
    manuscriptFlow q (hydrogenData.sender l) (hydrogenData.receiver l) =
      q.flow l := by
  change (if hydrogenData.receiver l = hydrogenData.receiver l
    then q.flow l else 0) = q.flow l
  exact if_pos rfl

theorem manuscriptBalanceNecessary (q : Plan hydrogenSize)
    (v : Value hydrogenSize) (h : manuscriptBalance q v) :
    hydrogenFrozenBalance q := by
  -- 每条线路的编号就是发送端，故端点表在实际线路上逐项还原公开潮流。
  -- 两侧分别筛选 (m,n) 和 (n,m)，求和项保持同一个有序下标。
  exact ⟨manuscriptFlow q, manuscriptFlowProjection q, h⟩

theorem strictResult : ∀ m : HydrogenResidual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model hydrogenSize)
      (yourCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified (yourCandidate m)
  intro z hz
  exact manuscriptBalanceNecessary (m.observe hydrogenData z)
    (m.value hydrogenData z)
    (Bound.rowHolds m hydrogenData manuscriptBalance z hz)

end
#print axioms strictResult
