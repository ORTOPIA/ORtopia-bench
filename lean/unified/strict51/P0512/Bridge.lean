import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p512Data 取 μ=1、基础率0、R=3、r=ρ=1、b=c=0、K=1/2、上限100；p512Plan 立即开工，首次成功时支付1并停工，均匀坐标 u 下成功时刻为 −log u，贴现因子为 u，期望利润为 (3−1)/2−1/2=1/2。
-- ROWS: p_data,d_jump,d_Plaw,d_S,d_E,d_nubar,d_W,d_HW,c_promise,d_C,d_U,obj,p_ref,d_Cref
-- CAVEAT: 取单阶段、空等待向量，仅特化遵约下无随机切换的首次成功；原稿未另定积分端点，正时刻取右连续累计积分及其左极限，连续漂移两侧相同；其余规律、偏离、隐藏变量和目标由任意剩余模型保留。

open Classical

abbrev P512Residual := ModelJudge.Model
  (WholeReference.Input p512Parameter)
  (WholeReference.Plan p512Parameter)
  (WholeReference.Value p512Parameter)

-- 首次成功前工作，遵约强度为 μ，随机切换强度为 q。
-- 时间积分无原子，故在成功时刻及其左极限使用同一个漂移积分。
def p512SourceDrift (x : WholeReference.Plan p512Parameter)
    (wm h hq : P512History → ℝ) (u : P512Sample) : ℝ :=
  p512WorkingIntegral
    (fun s => p512Data.rho * wm s + p512Data.effort
      - h s * p512Data.mu + hq s * x.intensity s)
    (p512Tau u)

-- 成功前 N、Q 均无跳跃，累计付款为 L₀。
-- 成功时到达积分增加 H，随机切换积分增加 Hᑫ·0。
-- d_HW 在实际到达上以付款后的 W 定义 Wᴺ。
def p512SourceRows (x : WholeReference.Plan p512Parameter)
    (_v : WholeReference.Value p512Parameter) : Prop :=
  x.planned = p512Planned →
  x.intensity = (fun _ => 0) →
  (∀ t, x.paid (.working t) = x.paid .initialNode) →
  ∃ (good : P512Sample → Prop)
    (wm w wn wq h hq : P512History → ℝ),
    p512Data.expect x.planned x.intensity
      (fun u => if good u then 1 else 0) = 1 ∧
    ∀ u, good u → 0 < p512Tau u →
      let a := P512History.success u
      let drift := p512SourceDrift x wm h hq u
      let dn := p512CountJump p512Arrivals a
      let dq := p512CountJump (fun _ => 0) a
      (dn = 1 → wn a = w a ∧ h a = wn a - wm a) ∧
      (dq = 1 → wq a = w a ∧ hq a = wm a - wq a) ∧
      wm a = w .initialNode + drift
        - (x.paid .initialNode - x.paid .initialNode)
        + 0 - 0 ∧
      w a = w .initialNode + drift
        - (x.paid a - x.paid .initialNode)
        + h a * (dn : ℝ) - hq a * (dq : ℝ)

theorem p512SourceNecessary
    (x : WholeReference.Plan p512Parameter)
    (v : WholeReference.Value p512Parameter)
    (hr : p512SourceRows x v) : p512Necessary x := by
  intro hd hqzero hl
  obtain ⟨good, wm, w, wn, wq, h, hq, hp, he⟩ :=
    hr hd hqzero hl
  refine ⟨good, hp, ?_⟩
  intro u hu ht
  obtain ⟨hn, hs, hleft, hright⟩ := he u hu ht
  refine ⟨wm (.success u), w (.success u), wn (.success u),
    wq (.success u), h (.success u), hq (.success u), hn, hs, ?_⟩
  -- 两侧承诺式相减，初始承诺及漂移抵消；付款跳额为 L_A−L₀。
  change w (.success u) - wm (.success u) =
    h (.success u) * (p512CountJump p512Arrivals (.success u) : ℝ)
      - hq (.success u) *
        (p512CountJump (fun _ => 0) (.success u) : ℝ)
      - (x.paid (.success u) - x.paid .initialNode)
  rw [hright, hleft]
  ring

def p512Candidate (m : P512Residual) : P512Residual :=
  Bound.atInput m p512Data p512SourceRows

theorem strictResult : ∀ m : P512Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p512Parameter)
      (p512Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified (p512Candidate m)
  intro y hy
  exact p512SourceNecessary (m.observe p512Data y) (m.value p512Data y)
    (Bound.rowHolds m p512Data p512SourceRows y hy)

end
#print axioms strictResult
