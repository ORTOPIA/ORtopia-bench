import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p511Input 取贴现率1、收入率4、两成本1、两组速率1和2；p511Plan 两初态立即停止、支付1、解约概率0，停止律为初态点质量，时间积分和剩余支付为零，运行初态利润为0−1+2=1。
-- ROWS: def_tau,def_L,def_u,def_W,def_Wm,init_term,admissible,def_Pi,def_v
-- CAVEAT: 仅解释立即停止的公开历史，停止后可常值延拓；起始前状态任取，抽签停时保留为隐藏变量，终止端点依冻结公式取大于等于，未将文字中的严格晚于替代公式。
open scoped Classical ENNReal

abbrev P511Residual :=
  ModelJudge.Model (Input p511Parameter) (Plan p511Parameter)
    (Value p511Parameter)

def p511SigmaTime (_ : p511Parameter.Stop) : ℝ≥0∞ := 0

def p511EndpointRows (x : Plan p511Parameter)
    (_ : Value p511Parameter) : Prop :=
  ∀ b : Prop, ∃ (tauX tau : ℝ≥0∞) (u wm : ℝ) (W : ℝ≥0∞ → ℝ),
    tau = min (p511SigmaTime x.stop) tauX ∧
    u = (x.payment b + 0) +
      p511Input.flow
        (p511Input.stoppedLaw b
          (fun h => if p511Input.up h then p511Input.breakSlow
                    else p511Input.repairFast)
          x.stop x.termination)
        p511Input.discount
        (fun h => (if p511Input.up h then p511Input.costUp
                   else p511Input.costDown) * (0 : ℝ)) ∧
    wm = W 0 ∧
    W 0 = wm ∧
    wm = u ∧
    (∀ t : ℝ≥0∞, t < ⊤ → tau ≤ t → W t = 0)

def p511Candidate (m : P511Residual) : P511Residual :=
  Bound.atInput m p511Input p511EndpointRows

theorem p511EndpointNecessary (x : Plan p511Parameter)
    (v : Value p511Parameter) (h : p511EndpointRows x v) :
    p511FrozenFragment p511Input () x := by
  intro b
  obtain ⟨tx, t, u, wm, W, ht, hu, _, hw, hm, he⟩ := h b
  refine ⟨u, W 0, wm, tx, t, ?_, ?_, hw, hm, ?_⟩
  · intro _
    exact ht
  · -- (0,τ] 为空，初始原子全额计入；全努力的懈怠指标为零。
    -- 点质量下支付期望等于该初态的累计初始支付。
    change u = (x.payment b + 0) + 0 at hu
    change u = x.payment b
    simpa only [add_zero] using hu
  · intro hstop
    exact he 0 (by simp) hstop

theorem strictResult : ∀ m : P511Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p511Parameter)
      (p511Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply (verified.2.2.2.2 (p511Candidate m) ?_).2
  intro y hy
  exact p511EndpointNecessary (m.observe p511Input y)
    (m.value p511Input y)
    (Bound.rowHolds m p511Input p511EndpointRows y hy)

end
#print axioms strictResult
