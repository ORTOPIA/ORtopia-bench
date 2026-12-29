import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: m=n=τ=c₁=a₁₁=f₁=p₁₁=1，参考分配分支取全拒绝方案；X 取满容量下两个动作的质量，ρ 按唯一类别求和，Val 按唯一资源求和，公开目标精确等于 Rev。
-- ROWS: f_sets,f_Rbox,f_Rt,f_Bin,f_Ur,f_E,f_rho,f_Rev,f_Val,f_terminal,c_cover_terminal,c_couple,obj
-- CAVEAT: 按 c_couple 文字明确要求逐方案等值，不从恒等展开推断等值；仅用需求为一的合法单期输入，隐藏联合决策及其余行允许任意补全。

open scoped BigOperators

abbrev P448SheetModel :=
  ModelJudge.Model (Input (p448Parameter true))
    (Plan (p448Parameter true)) (Value (p448Parameter true))

def p448SheetAction (u : Bool) : Action (p448Parameter true) :=
  fun _ => u

def p448SheetRho (u : Bool) : ℝ :=
  ∑ j : Fin 1, (p448Data true 1).chance 0 j *
    (p448Data true 1).fare j *
    (if p448SheetAction u j then 1 else 0)

def p448SheetMass (X : Allocation (p448Parameter true)) (u : Bool) : ℝ :=
  X.mass 0 (p448Full true) (p448SheetAction u)

def p448SheetRev (X : Allocation (p448Parameter true)) : ℝ :=
  p448SheetRho false * p448SheetMass X false +
  p448SheetRho true * p448SheetMass X true

def p448SheetVal (z : Valuation (p448Parameter true)) : ℝ :=
  z.offset 0 + ∑ i : Fin 1,
    z.bid 0 i * ((p448Parameter true).capacity i : ℝ)

-- 首期也是末期，唯一状态为满容量。两个动作分别消耗零和一，均满足资源上界。
-- 因此收入和恰有拒绝、接受两项，覆盖右侧的后续价值由终端边界消去。
def p448SheetRows (_ : Plan (p448Parameter true)) (v : ℝ) : Prop :=
  ∃ (X : Allocation (p448Parameter true))
    (z : Valuation (p448Parameter true)),
    (∀ u : Bool,
      (∀ i j : Fin 1,
        (p448Data true 1).use i j *
          (if p448SheetAction u j then (1 : ℤ) else 0) ≤
          ((p448Full true i).val : ℤ)) →
      p448SheetRho u ≤ z.offset 0 +
        ∑ i : Fin 1, z.bid 0 i * ((p448Full true i).val : ℝ)) ∧
    p448SheetVal z = p448SheetRev X ∧
    v = p448SheetRev X

theorem p448SheetRhoExact (u : Bool) :
    p448SheetRho u = p448Rho u := by
  unfold p448SheetRho
  rw [Fin.sum_univ_one]
  rfl

theorem p448SheetRevExact (X : Allocation (p448Parameter true)) :
    p448SheetRev X = p448Rev (p448SheetMass X) := by
  unfold p448SheetRev p448Rev
  rw [p448SheetRhoExact, p448SheetRhoExact]

theorem p448SheetNecessary (p : Plan (p448Parameter true)) (v : ℝ)
    (h : p448SheetRows p v) : p448CoupledFragment v := by
  obtain ⟨X, z, hc, he, hv⟩ := h
  refine ⟨p448SheetMass X, z.offset 0, z.bid 0 (0 : Fin 1), ?_, ?_, ?_⟩
  · intro u
    have hu := hc u (by
      intro i j
      change (1 : ℤ) * (if u then 1 else 0) ≤ 1
      cases u <;> norm_num)
    rw [p448SheetRhoExact, Fin.sum_univ_one] at hu
    simpa [p448Full] using hu
  · unfold p448SheetVal at he
    rw [Fin.sum_univ_one, p448SheetRevExact] at he
    simpa [p448Parameter, p448Val] using he
  · exact hv.trans (p448SheetRevExact X)

def p448SheetCandidate (m : P448SheetModel) : P448SheetModel :=
  Bound.atInput m (p448Data true 1) p448SheetRows

theorem strictResult : ∀ m : P448SheetModel,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (p448Parameter true))
      (p448SheetCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified true (p448SheetCandidate m)
  refine Or.inr (Or.inl ⟨rfl, ?_⟩)
  intro y hy
  exact p448SheetNecessary _ _
    (Bound.rowHolds m (p448Data true 1) p448SheetRows y hy)

end
#print axioms strictResult
