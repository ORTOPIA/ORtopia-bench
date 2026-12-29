import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 六站单机输入取 data408，公开 x 取空载次数矩阵，F 为 Leg408，κ 与 a 为隐藏分配和准备时刻，按到达和出发指示和计算停车数，最小化异站距离乘次数之和。
-- ROWS: set_V,set_P,inp_task,inp_cap,inp_speed,def_sigma,def_F,def_attr,def_time,def_N,con_execute,con_release,con_location,con_park,obj
-- CAVEAT: 个体按正整数编号，未绑定的任务下标在单任务域唯一；允许零距离、零装卸和同时完成，最大值保留全部并列前驱，不要求串行核验。

open scoped BigOperators Classical

abbrev Judge408 :=
  ModelJudge.Model (Input par408) (Plan par408) (Value par408)

def mileage408 (q : Plan par408) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then data408.distance i j * (q i j : ℝ) else 0

def sourceRows408 (q : Plan par408) (z : Value par408) : Prop :=
  z = mileage408 q ∧
  ∃ (t : WholeReference.Task par408)
    (κ : Leg408 q → Vehicle408) (a : Leg408 q → ℝ),
    (∀ h, release408 h ≤ a h) ∧
    (∀ L : Finset (Leg408 q), (∀ h, h ∈ L) →
      ∀ (v : Site408) (τ : ℝ), 0 ≤ τ →
        0 ≤ stock408 t a L v τ ∧
        stock408 t a L v τ ≤ (data408.capacity v : ℤ)) ∧
    (∀ (u : Vehicle408) (h g : Leg408 q),
      κ h = u → κ g = u → g ≠ h →
      completion408 t a g ≤ a h →
      IsGreatest
        {s : ℝ | ∃ r : Leg408 q, κ r = u ∧ r ≠ h ∧
          completion408 t a r ≤ a h ∧ a r = s}
        (a g) →
      destination408 g = origin408 h)

def candidate408 (m : Judge408) : Judge408 :=
  Bound.atInput m data408 sourceRows408

theorem rowsImplyFragment408 (q : Plan par408) (z : Value par408)
    (hs : sourceRows408 q z) : fragment408 q := by
  obtain ⟨_, t, κ, a, hr, hp, hl⟩ := hs
  refine ⟨t, κ, a, hr, ?_, ?_⟩
  · intro L hall v τ hτ
    exact (hp L hall v τ hτ).2
  · intro h g hg hmax
    -- 取本次飞行所用个体，前驱自身提供最大值集合的成员证据。
    apply hl (κ h) h g rfl hg.2.1 hg.1 hg.2.2
    refine ⟨⟨g, hg.2.1, hg.1, hg.2.2, rfl⟩, ?_⟩
    intro s hs'
    obtain ⟨r, hu, hn, hc, he⟩ := hs'
    rw [← he]
    exact hmax r ⟨hn, hu, hc⟩

-- 参考在时刻零依次执行载货与空载，唯一空载边的距离为零。
-- 原稿在站一、载货到达时刻的停车上界迫使空载已出发。
-- 两段完成时刻均等于准备时刻，故空载是载货唯一前驱，位置式要求站二等于站零。
theorem strictResult : ∀ m : Judge408,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par408) (candidate408 m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  have hrows : ∀ r : (candidate408 m).Raw data408,
      (candidate408 m).feasible data408 r →
      fragment408 ((candidate408 m).observe data408 r) := by
    intro r hr
    exact rowsImplyFragment408 (m.observe data408 r) (m.value data408 r)
      (Bound.rowHolds m data408 sourceRows408 r hr)
  exact (verified.2.2.2.2.2.2 (candidate408 m) hrows).2

end
#print axioms strictResult
