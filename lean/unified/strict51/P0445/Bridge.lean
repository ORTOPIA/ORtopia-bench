import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: n=t=1 对应 p445Par、p445Data，普通价格 q 的强度为 1/(1+q)²，关闭强度为零，公开策略逐点读取 u 的对应强度，最大化的精确期望收入由 m.value 保留，参考无销售运行收入为零。
-- ROWS: n_dom,t_dom,P_def,lam_dom,H_def,u_def,u_admissible,u_shutdown,U_def,N_props,pS_lamS,J_def,objective
-- CAVEAT: 采用一般正则需求，关闭价格为正无穷，原稿未赋予策略私有随机种子，参考按完整函数观察且不作时间几乎处处等价处理，反例仅用起点空历史的差异。

open Set

abbrev P445Completion :=
  ModelJudge.Model (Input p445Par) (Plan p445Par) (Value p445Par)

def p445DemandAt : P445Price → ℝ
  | none => 0
  | some q => 1 / (1 + q.val) ^ 2

def p445PriceAt (l : ℝ) : P445Price :=
  if l = 0 then none
  else some ⟨max 0 (p445Data.inverse l), by
    change (0 : ℝ) ≤ max 0 (p445Data.inverse l)
    exact le_max_left (0 : ℝ) (p445Data.inverse l)⟩

theorem p445PriceRoundTrip (q : P445Price) :
    p445PriceAt (p445DemandAt q) = q := by
  cases q with
  | none => simp [p445DemandAt, p445PriceAt]
  | some q =>
    change p445PriceAt (p445Data.demand q.val) = some q
    unfold p445PriceAt
    rw [if_neg (p445Positive q.val q.property).ne']
    apply congrArg Option.some
    apply Subtype.ext
    change max 0 (p445Data.inverse (p445Data.demand q.val)) = q.val
    have hq : (0 : ℝ) ≤ q.val := q.property
    rw [p445Inverse q.val hq, max_eq_right hq]

-- 库存为一时，历史长度分别为零和一，后者的唯一销售时刻属于 (0,s]。
-- 公开强度按同一价格函数投影，种子只用于指定参考方案的读取坐标。
def p445SourceRows (v : Plan p445Par) (_ : Value p445Par) : Prop :=
  ∃ u : P445OriginalPolicy,
    (∀ s : Ici (0 : ℝ), ∀ h : P445History s.val,
      p445DemandAt (u s h) ∈ Icc (0 : ℝ) 1 ∧
      u s h = p445PriceAt (p445DemandAt (u s h))) ∧
    (∀ s : Ici (0 : ℝ), ∀ e : Ioc (0 : ℝ) s.val,
      u s (some e) = none ∧ p445DemandAt (u s (some e)) = 0) ∧
    (∀ s : Ici (0 : ℝ), s.val ≤ p445Data.horizon →
      ∀ b ∈ Icc (0 : ℝ) 1,
        v.rate 0 (fun _ => 0) b s.val = p445DemandAt (u s none)) ∧
    (∀ s : Ici (0 : ℝ), s.val ≤ p445Data.horizon →
      ∀ e : Ioc (0 : ℝ) s.val, ∀ b ∈ Icc (0 : ℝ) 1,
        v.rate 1 (fun _ => e.val) b s.val =
          p445DemandAt (u s (some e)))

-- 实际需求像集为闭区间 [0,1]，逆价格在正强度像上恢复普通价格。
-- 因此逆价格定义中的非负截断在所有可达正强度上均不改变结果。
theorem p445AdmissiblePrice (q : P445Price) :
    p445DemandAt q ∈ Icc (0 : ℝ) 1 ∧
    q = p445PriceAt (p445DemandAt q) := by
  refine ⟨?_, (p445PriceRoundTrip q).symm⟩
  rw [← p445Image]
  cases q with
  | none => exact Or.inl rfl
  | some q => exact Or.inr ⟨q.val, q.property, rfl⟩

theorem p445RowsToFragment (v : Plan p445Par) (j : Value p445Par)
    (h : p445SourceRows v j) : p445Fragment v := by
  obtain ⟨u, _, hs, he, _⟩ := h
  let start : Ici (0 : ℝ) := ⟨0, left_mem_Ici⟩
  -- H_def 在零时刻没有可选的正销售时刻，实际历史只能是空元组。
  let H : ℝ → P445History 0 := fun _ => none
  let price : ℝ → P445Price := fun b => u start (H b)
  let intensity : ℝ → ℝ := fun b => p445DemandAt (price b)
  refine ⟨u, p445DemandAt, H, price, intensity, rfl, ?_, ?_, ?_⟩
  · intro q
    rfl
  · intro s e
    exact (hs s e).1
  · intro b hb
    refine ⟨rfl, rfl, ?_⟩
    have ht : start.val ≤ p445Data.horizon := by
      change (0 : ℝ) ≤ 1
      exact zero_le_one
    exact he start ht b hb

-- 其余原稿条件、概率律和收益计算保留在任意补全模型中。
-- 仅在已由 p445Accepted 核验的输入上附加上述必要行。
def p445Candidate (m : P445Completion) : P445Completion :=
  Bound.atInput m p445Data p445SourceRows

theorem strictResult : ∀ m : P445Completion,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p445Par) (p445Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2 (p445Candidate m)
  intro x hx
  exact p445RowsToFragment (m.observe p445Data x) (m.value p445Data x)
    (Bound.rowHolds m p445Data p445SourceRows x hx)

end
#print axioms strictResult
