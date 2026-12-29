import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: data461 的空历史与单订单历史各占一半，唯一厨师和车辆编号均为零；策略取 policy461 1，按 stage 更新待运订单，按 cost 的计划差累计并积分得精确目标零。
-- ROWS: in_period,def_period,def_times,def_Ikt,def_Tk,pol_x,c_domains,c_start_once,c_chef_plan_recover,c_hist_start_fix,tr_I,tr_psi,tr_Theta,tr_tr,tr_final,def_D,def_DD,def_J,obj
-- CAVEAT: 采用一般有限需求域及已导入片段的备餐时长一、第三期出发实例，非复核所述零备餐实例；允许两种时段起点，历史开工固定不扩大当前求和域，不使用本批或自备实例条件。

open Classical
open scoped BigOperators

abbrev Residual461 :=
  ModelJudge.Model (Input par461) (Plan par461) ℝ

def compatible461 (i : Order par461) : Finset (Chef par461) :=
  Finset.univ.filter fun c => data461.team c = i.food

theorem compatibleUnique461 (i : Order par461) :
    compatible461 i = {0} := by
  ext c
  have hc : c = 0 := Subsingleton.elim _ _
  have hf : data461.team c = i.food := Subsingleton.elim _ _
  simp [compatible461, hf, hc, show data461.team 0 = i.food from
    Subsingleton.elim _ _]

def sourceKitchen461 (s : State par461) (x : Schedule par461) : Prop :=
  ∃ b : ℕ, (b = 0 ∨ b = 1) ∧
  ∃ U : Finset ℕ,
    (∀ t, t ∈ U ↔ b ≤ t ∧ s.now ≤ (t : ℝ) ∧
      (t : ℝ) ≤ data461.horizon) ∧
  ∃ z : Order par461 → Chef par461 → ℕ → ℕ,
    (∀ i ∈ s.pending, ∀ c, ∀ t ∈ U,
      z i c t = 0 ∨ z i c t = 1) ∧
    (∀ i ∈ s.pending,
      (∑ c ∈ compatible461 i, ∑ t ∈ U, z i c t) = 1) ∧
    (∀ i c t, s.prior.job i = some (c,t) →
      (t : ℝ) ≤ s.now → z i c t = 1) ∧
    ∀ c : Chef par461,
      ∃ m : ℕ, ∃ u : Fin m → ℕ, ∃ j : Fin m → Order par461,
        StrictMono u ∧
        (∀ t, (∃ n, u n = t) ↔
          t ∈ U ∧ 1 ≤ ∑ i ∈ s.pending, z i c t) ∧
        (∀ n, (∑ i ∈ s.pending, z i c (u n)) = 1 ∧
          j n ∈ s.pending ∧ z (j n) c (u n) = 1 ∧
          x.job (j n) = some (c,u n))

theorem projectKitchen461 (s : State par461) (x : Schedule par461)
    (h : sourceKitchen461 s x) : fragment461 s x := by
  obtain ⟨b, hb, U, hU, z, hbit, honce, _, hrecover⟩ := h
  refine ⟨b, hb, U, hU, fun i t => z i 0 t,
    fun i hi t ht => hbit i hi 0 t ht, ?_, hrecover 0⟩
  intro i hi
  have hsum := honce i hi
  rw [compatibleUnique461, Finset.sum_singleton] at hsum
  exact hsum

-- 单订单历史为真分支，第一次到单时刻为二分之一，末次无新单。
-- 逐次使用公开动作，严格晚于截止的行程保留其订单，等于截止的行程只保留行程。
def sourceRows461 (π : Plan par461) (_value : ℝ) : Prop :=
  let s₀ := initial data461
  let s₁ := advance data461 s₀ (π s₀) (some order461)
  let s₂ := advance data461 s₁ (π s₁) none
  sourceKitchen461 s₂ (π s₂)

theorem sourceTerminal461 (π : Plan par461) (v : ℝ)
    (h : sourceRows461 π v) : terminalClause461 π := by
  let s := stage data461 π true (finalIndex data461 true)
  change sourceKitchen461 s (π s) at h
  exact projectKitchen461 s (π s) h

def yourCandidate (m : Residual461) : Residual461 :=
  Bound.atInput m data461 sourceRows461

theorem candidateHonors461 (m : Residual461) :
    honors461 (yourCandidate m) := by
  intro r hr
  exact sourceTerminal461 (m.observe data461 r) (m.value data461 r)
    (Bound.rowHolds m data461 sourceRows461 r hr)

-- 第三期出发严格晚于截止，末次仍待运。当前窗口只有第二、三期。
-- 专属厨师求和为一，恢复序列必须将选中时段写回公开工作安排。
-- 参考策略保留第一期开工，故任意隐藏补全均无法实现同一策略和零目标。
theorem strictResult : ∀ m : Residual461,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par461)
      (yourCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  exact (verified.2.2.2.2.2.2.2 (yourCandidate m)
    (candidateHonors461 m)).2

end
#print axioms strictResult
