import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: T=n=1、m=2，p458Data 的两点收益为一和三且各占一半；p458Decision 立即接受，汇总目标 obj 为二；低收益路径上按 f13 扣减预算，用 f08 空计数计算 f22 最大值，再由 f23、f30 加上 f07 均值。
-- ROWS: f01,f02,f03,f04,f05,f06,f07,f08,f12,f13,f16,f17,f18,f19,f20,f21,f22,f23,f30
-- CAVEAT: 取两点等概率空间及其幂集，公开类型恒定；原稿未单列支出后预算生成式，按实际接受支出解释，仅特化正概率低收益路径的接受标记，不将实收等同于期望收益。
open scoped BigOperators

abbrev P458Residual :=
  ModelJudge.Model (Input p458Dim) (Plan p458Dim) (Value p458Dim)

def p458FrozenRows (u : Plan p458Dim) (_v : Value p458Dim) : Prop :=
  (u.policy 1 p458Data.resource p458Data.probes).first 0 = First.accept →
  ∃ (bh bp : ℕ) (z : Public p458Dim → ℝ) (avg opt ext : ℝ),
    bh = p458Data.resource - 1 ∧
    bp = p458Data.probes ∧
    (∀ j, z j = ((([] : List (Public p458Dim)).filter
      (fun i => i = j)).length : ℝ)) ∧
    avg = (∑ k, p458Data.outcomeProb 0 k * p458Data.reward 0 k) ∧
    IsGreatest {w : ℝ | ∃ y, feasibleLP p458Data bh bp z y ∧
      obj p458Data y = w} opt ∧
    ext = opt ∧
    u.conditionalRelaxation [] bh bp 0 0 First.accept = avg + ext

theorem p458FrozenImplies (u : Plan p458Dim) (v : Value p458Dim)
    (hr : p458FrozenRows u v) : p458F30 u := by
  intro ha
  obtain ⟨bh, bp, z, avg, opt, ext, hh, hp, hz, havg, hmax, he, hu⟩ :=
    hr ha
  -- 单期接受消耗唯一资源，探测预算不变，剩余序列为空。
  change bh = 0 at hh
  change bp = 0 at hp
  subst bh
  subst bp
  have hz0 : z = fun _ => 0 := by
    funext j
    rw [hz j]
    change ((0 : ℕ) : ℝ) = 0
    exact Nat.cast_zero
  subst z
  -- f22 的最大值属于可行目标集，且支配每个可行目标。
  obtain ⟨hmem, hub⟩ := hmax
  obtain ⟨y, hy, hval⟩ := hmem
  have hbest : best p458Data 0 0 (fun _ => 0) y := by
    refine ⟨hy, ?_⟩
    intro x hx
    rw [hval]
    exact hub ⟨x, hx, rfl⟩
  -- f23 在零预算处取有限最大值，f30 接受项使用均值。
  exact ⟨avg, ext, y, havg, hbest, he.trans hval.symm, hu⟩

def p458Candidate (m : P458Residual) : P458Residual :=
  Bound.atInput m p458Data p458FrozenRows

theorem strictResult : ∀ m : P458Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p458Dim)
      (p458Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  obtain ⟨_, _, _, _, _, _, _, _, _, hsep⟩ := verified
  apply (hsep (p458Candidate m) ?_).2
  intro x hx
  exact Or.inl (p458FrozenImplies (m.observe p458Data x)
    (m.value p458Data x) (Bound.rowHolds m p458Data p458FrozenRows x hx))

end
#print axioms strictResult
