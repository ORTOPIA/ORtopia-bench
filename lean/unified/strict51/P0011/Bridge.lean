import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: n=1、F为空、K为单车，原输入取p11Data及p11A false，x,z,w,u,y,ta,ts对应Plan各字段；路线0→1→2→3仅弧(0,1)计费1，等待为零，最小化目标为1。
-- ROWS: def_I,def_J,valid_windows,arc_support,job_outdegree,objective
-- CAVEAT: 原稿未要求给定弧集覆盖每个作业的出弧；固定合法弧集{(0,1),(2,3)}，参考输入不含弧表，补回零距离弧(1,2)时本反例不再分离。

theorem p11FrozenInput :
    (p11Original false).accepts p11Data ∧
    (∀ i j : P11N, p11A false i j = true →
      i ≠ p11Finish ∧ j ≠ p11Depot) ∧
    (p11Original false).value p11Data p11Plan = 1 := by
  refine ⟨p11_valid_data, ?_, ?_⟩
  · intro i j h
    have ha := p11_arc_domain false i j h
    exact ⟨ha.1, ha.2.1⟩
  · change p11Score p11Data p11Plan (p11Bill false p11Data) = 1
    rw [p11_same_billing]
    exact p11_cost

theorem strictResult :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p11Par)
      (p11Original false) := by
  apply PlanGraph.Strict.refuted_iff.mpr
  intro he
  obtain ⟨x, hx, _, _⟩ :=
    (he.2 p11Data p11_reference_accepts p11Plan 1).mp
      p11_reference_reachable
  -- 原模型首项保留弧支持及全部作业出度，取货作业对应(0,false)。
  have hf : p11Fragment (p11A false) x.drives := hx.1
  have hz : ∀ j : P11N, x.drives p11Pickup j = false := by
    intro j
    apply hf.1 p11Pickup j
    simp [p11A]
  -- J排除起点车场，其余每项均由弧支持化为零，故出度不可能为一。
  have ho : p11Out x.drives p11Pickup = 1 := hf.2 (0, false)
  simp [p11Out, hz, p11Bit] at ho

end
#print axioms strictResult
