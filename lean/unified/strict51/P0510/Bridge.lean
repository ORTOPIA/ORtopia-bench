import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p510Data 取两类系数2和1、各半占比、保留效用及工资上限1、贴现率2、波动率1、平方根效用，单聘好经理恒薪9/16零努力的效用为3/2和3/4，条件利润为−9/16，双聘恒薪1零努力的加权利润为−1。
-- ROWS: type_order,comp_set,effort_set,cost_fn,util_power,discount,noise,reserve,shares,proc_sets,manager_utility,ic_truthful,ic_misreport,cont_truthful,value_recycling,menu_Ds,Jg_def,Jb_def,objective,VD_def,fallback
-- CAVEAT: 主定理比较原稿明确最大化的双合同筛选菜单与参考的双制度公开图，单聘属于另列的VD基准。若合并两制度则此分离不适用，另证逐字强制再分解与双聘保底冲突，不将辅助等式强加于主问题。历史及折现评价按接口全称量化，不将单点空间当作布朗空间。

abbrev P510Residual (p : Parameter) :=
  ModelJudge.Model (Input p) (Plan p) (Value p)

def p510Single (p : Parameter) : Plan p where
  hireBoth := False
  goodWage := fun _ => (3 / 4 : ℝ) ^ 2
  goodEffort := fun _ => 0
  badWage := fun _ => 0
  badEffort := fun _ => 0

-- 增补常数工资的公开可测性。用所有常数过程均公开可测的环境作输入，
-- 不对备选努力、其诱导测度或其余非恒定过程作任何额外限定。
structure P510PublicEnvironment (p : Parameter) extends P510Environment p where
  constantObserved : ∀ z : ℝ, observed (fun _ => z)

theorem p510SingleFacts (p : Parameter) (e : P510PublicEnvironment p) :
    (WholeReference.model p).accepts (p510Data p e.toP510Environment) ∧
    PlanGraph.Reachable (WholeReference.model p)
      (p510Data p e.toP510Environment) (p510Single p) (-(9 / 16 : ℝ)) := by
  let d := p510Data p e.toP510Environment
  have hs : Real.sqrt ((3 / 4 : ℝ) ^ 2) = 3 / 4 :=
    Real.sqrt_sq (by norm_num)
  have hg :
      e.normalized 2 1 (fun _ => 0)
        (fun _ => 2 * Real.sqrt ((3 / 4 : ℝ) ^ 2) - 0) = 3 / 2 := by
    rw [e.permanent, hs]
    norm_num
  have hb :
      e.normalized 2 1 (fun _ => 0)
        (fun _ => 1 * Real.sqrt ((3 / 4 : ℝ) ^ 2) - 0) = 3 / 4 := by
    rw [e.permanent, hs]
    norm_num
  have hf : (WholeReference.model p).feasible d (p510Single p) := by
    refine ⟨⟨⟨e.constantObserved ((3 / 4 : ℝ) ^ 2), e.observedZero,
      ⟨e.progressiveZero, fun _ => Or.inl rfl⟩, ?_⟩, ?_⟩,
      fun h => False.elim h, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    · intro h
      change (0 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 ∧ (3 / 4 : ℝ) ^ 2 ≤ 1
      norm_num
    · change e.normalized 2 1 (fun _ => 0)
        (fun _ => 2 * Real.sqrt ((3 / 4 : ℝ) ^ 2) - 0) ≥ 1
      rw [hg]
      norm_num
    · intro a ha
      have hgood := p510Deviation p e.toP510Environment a ha.1 ha.2
        (2 * Real.sqrt ((3 / 4 : ℝ) ^ 2))
      have hbad := p510Deviation p e.toP510Environment a ha.1 ha.2
        (1 * Real.sqrt ((3 / 4 : ℝ) ^ 2))
      refine ⟨hgood, fun h => False.elim h, fun _ => ?_⟩
      exact hbad.trans (hb.le.trans (by change (3 / 4 : ℝ) ≤ 1; norm_num))
  have hv : (WholeReference.model p).value d (p510Single p) =
      (-(9 / 16 : ℝ)) := by
    have hbranch (b : Prop) [Decidable b] (hn : ¬ b) (v : ℝ) :
        (if b then v else
          e.normalized 2 1 (fun _ => 0)
            (fun _ => 0 - (3 / 4 : ℝ) ^ 2)) = -(9 / 16 : ℝ) := by
      rw [if_neg hn, e.permanent]
      norm_num
    exact @hbranch False (Classical.propDecidable False) (fun h => h)
      (d.probGood * d.normalized d.discount d.volatility
        (p510Single p).goodEffort
        (fun h => (p510Single p).goodEffort h - (p510Single p).goodWage h) +
       d.probBad * d.normalized d.discount d.volatility
        (p510Single p).badEffort
        (fun h => (p510Single p).badEffort h - (p510Single p).badWage h))
  exact ⟨(p510ReferenceFacts p e.toP510Environment).1,
    p510Single p, hf, rfl, hv⟩

-- 两份合约各自的公开实现只读报酬及如实建议努力。
-- 两份合约即使同薪同努力仍分别供两个类型如实接受。
-- 单聘编码中的空缺合约与实际提供的零薪合约由雇用标志区分。
structure P510Contract (p : Parameter) where
  wage : p.History → ℝ
  effort : p.History → ℝ

def p510ScreenProjection (p : Parameter)
    (good bad : P510Contract p) : Plan p where
  hireBoth := True
  goodWage := good.wage
  goodEffort := good.effort
  badWage := bad.wage
  badEffort := bad.effort

def p510Rectangle (p : Parameter) (d : Input p) (x y : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ d.thetaBad * d.utility d.wageCap) ∧
  (0 ≤ y ∧ y ≤ d.thetaGood * d.utility d.wageCap)

-- E、Jg、Jb 仅在两对承诺处取值，域外延拓无关。
-- 其余可信性动态、上确界和实现条件留给任意剩余模型。
-- 不要求给定公开实现本身达到条件利润上确界。
def p510ScreenRows (p : Parameter) (d : Input p)
    (s : Plan p) (profit : Value p) : Prop :=
  ∃ (good bad : P510Contract p)
    (wbc wg wb wgc : ℝ) (E : ℝ → ℝ → Prop)
    (Jg Jb : ℝ → ℝ → ℝ),
    s = p510ScreenProjection p good bad ∧
    p510Rectangle p d wbc wg ∧
    p510Rectangle p d wb wgc ∧
    E wbc wg ∧ E wb wgc ∧
    d.reservation ≤ wb ∧ wgc ≤ wg ∧ wbc ≤ wb ∧
    profit = d.probGood * Jg wbc wg + d.probBad * Jb wb wgc

def p510ScreenCandidate (p : Parameter) (e : P510PublicEnvironment p)
    (m : P510Residual p) : P510Residual p :=
  Bound.atInput m (p510Data p e.toP510Environment)
    (p510ScreenRows p (p510Data p e.toP510Environment))

theorem p510ScreenNoSingle (p : Parameter) (e : P510PublicEnvironment p)
    (m : P510Residual p) (v : ℝ) :
    ¬ PlanGraph.Reachable (p510ScreenCandidate p e m)
      (p510Data p e.toP510Environment) (p510Single p) v := by
  rintro ⟨x, hx, ho, _⟩
  have hr := Bound.rowHolds m (p510Data p e.toP510Environment)
    (p510ScreenRows p (p510Data p e.toP510Environment)) x hx
  obtain ⟨good, bad, wbc, wg, wb, wgc, E, Jg, Jb, hproj, _⟩ := hr
  have he : p510Single p = p510ScreenProjection p good bad :=
    ho.symm.trans hproj
  have hh := congrArg (fun s : Plan p => s.hireBoth) he
  change False = True at hh
  exact hh.symm ▸ True.intro

-- 以下独立检验另一口径，允许单聘分支，只在双聘零努力时
-- 按原稿逐字施加坏经理如实状态的再分解。取基础测度为零努力测度，
-- 此时初值和条件期望的几乎处处等式在同一非平凡滤子上成立。
def p510LiteralRows (p : Parameter) (d : Input p)
    (s : Plan p) (_profit : Value p) : Prop :=
  s.hireBoth →
  s.badEffort = (fun _ => 0) →
  ∃ (wb : ℝ) (Ω : Type) (μ : Filter Ω)
    (W : ℝ → Ω → ℝ) (history : ℝ → Ω → p.History)
    (integral : ℝ → ℝ → (ℝ → Ω → ℝ) → Ω → ℝ)
    (C : (Ω → ℝ) → Ω → ℝ),
    wb = d.normalized d.discount d.volatility s.badEffort
      (fun h => d.thetaBad * d.utility (s.badWage h) -
        d.effortCost (s.badEffort h)) ∧
    d.reservation ≤ wb ∧
    μ.NeBot ∧
    (∀ (f : Ω → ℝ) (z : ℝ),
      (∀ᶠ ω in μ, f ω = z) → (∀ᶠ ω in μ, C f ω = z)) ∧
    (∀ (f : ℝ → Ω → ℝ) (ω : Ω), integral 0 0 f ω = 0) ∧
    (∀ᶠ ω in μ, W 0 ω = wb) ∧
    (∀ᶠ ω in μ, W 0 ω =
      d.discount * C (fun η =>
        integral 0 0 (fun t ξ =>
          Real.exp (-d.discount * (t - 0)) *
          (d.thetaBad * d.utility (s.badWage (history t ξ)) -
            d.effortCost (s.badEffort (history t ξ)))) η +
        Real.exp (-d.discount * ((0 : ℝ) - 0)) * W 0 η) ω)

theorem p510LiteralToStopped (p : Parameter) (d : Input p)
    (s : Plan p) (v : Value p) (hr : p510LiteralRows p d s v)
    (hh : s.hireBoth) (hz : s.badEffort = (fun _ => 0)) :
    p510StoppedFragment p d s := by
  obtain ⟨wb, Ω, μ, W, history, integral, C, hv, hp, hn, hc, hi, hw, hs⟩ :=
    hr hh hz
  refine ⟨wb, Ω, μ, W, C, hv, hp, hn, hc, hw, ?_⟩
  simp only [hi] at hs
  exact hs

def p510LiteralCandidate (p : Parameter) (e : P510Environment p)
    (m : P510Residual p) : P510Residual p :=
  Bound.atInput m (p510Data p e) (p510LiteralRows p (p510Data p e))

-- fallback 明写的双聘保底实现恰为 p510Both。
-- 零时停时给出 wb=2*wb，故即使只对这一实现施加再分解也会冲突。
theorem p510LiteralNoFallback (p : Parameter) (e : P510Environment p)
    (m : P510Residual p) (v : ℝ) :
    ¬ PlanGraph.Reachable (p510LiteralCandidate p e m)
      (p510Data p e) (p510Both p) v := by
  rintro ⟨x, hx, ho, _⟩
  have hr := Bound.rowHolds m (p510Data p e)
    (p510LiteralRows p (p510Data p e)) x hx
  change m.observe (p510Data p e) x = p510Both p at ho
  rw [ho] at hr
  have hs := p510LiteralToStopped p (p510Data p e) (p510Both p)
    (m.value (p510Data p e) x) hr True.intro rfl
  rcases p510StoppedRestriction p (p510Data p e) (p510Both p) hs with
    hd | ⟨hp, _⟩
  · norm_num [p510Data] at hd
  · norm_num [p510Data] at hp

theorem p510LiteralResult : ∀ (p : Parameter) (e : P510Environment p)
    (m : P510Residual p),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (p510LiteralCandidate p e m) := by
  intro p e m
  apply PlanGraph.Strict.refuted_iff.mpr
  intro heq
  obtain ⟨ha, _, _, hr⟩ := p510ReferenceFacts p e
  exact p510LiteralNoFallback p e m (-1)
    ((heq.2 (p510Data p e) ha (p510Both p) (-1)).mp hr)

-- 主问题的分离只使用筛选菜单的两份合约投影，完全不依赖再分解、
-- 边界方程或保底断言。若把 VD 也作为可选制度，单聘见证不再分离，
-- 且不能由上述辅助冲突推断删去再分解后的合并制度不等价。
theorem strictResult : ∀ (p : Parameter) (e : P510PublicEnvironment p)
    (m : P510Residual p),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (p510ScreenCandidate p e m) := by
  intro p e m
  apply PlanGraph.Strict.refuted_iff.mpr
  intro heq
  obtain ⟨ha, hr⟩ := p510SingleFacts p e
  exact p510ScreenNoSingle p e m (-(9 / 16 : ℝ))
    ((heq.2 (p510Data p e.toP510Environment) ha
      (p510Single p) (-(9 / 16 : ℝ))).mp hr)

end
#print axioms strictResult
