import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 一店两期取 p514Input，店存2、仓存1，独立均匀需求由 p514Expect 积分；公开规则为 ship，首期按目标、截尾销量和结转生成次期历史，缺货与持有费各为1，运输及处置费为0，总期望成本为3/2。
-- ROWS: public_data,density_class,cdf,demand_law,initial_state,history,policy_information,target_level,sales,inventory_transition,warehouse_transition,feasibility,feasible_set,adjusted_costs,cost,objective
-- CAVEAT: 历史空间按支撑内可生成的观测记录解释，完整规则逐点比较；原稿未规定按几乎处处相等取商，首期需求3/2生成的零概率历史仍受规则非负值域约束。

abbrev P514Residual :=
  ModelJudge.Model (Input p514Parameter) (Plan p514Parameter)
    (Value p514Parameter)

def p514SourceRows (p : Plan p514Parameter) (_v : Value p514Parameter) : Prop :=
  let q := p.ship p514Start 0
  0 ≤ q ∧
  ∀ d : ℝ, d ∈ Set.Icc (1 : ℝ) 2 → q ≤ 1 →
    let y := 2 + q
    let s := min y d
    let h : P514History := ⟨[(2, q, s)], max (y - d) 0, 1 - q⟩
    0 ≤ p.ship h 0

def p514Candidate (m : P514Residual) : P514Residual :=
  Bound.atInput m p514Input p514SourceRows

theorem p514RowsToInformation (p : Plan p514Parameter)
    (v : Value p514Parameter) (hr : p514SourceRows p v) :
    p514InformationFragment p := by
  -- 首期历史是单点，次期仅取由首期公开决定和支撑内需求生成的历史。
  let domain : Set P514History :=
    {h | p514PossibleSecond (p.ship p514Start 0) h}
  have hn : ∀ h : ↥domain, 0 ≤ p.ship h.val 0 := by
    intro h
    have hh : p514PossibleSecond (p.ship p514Start 0) h.val := h.property
    obtain ⟨d, y, s, inventory, remainder, hd, _, hq,
      hy, hs, hi, hw, he⟩ := hh
    -- 依次消去目标、销量、店存及仓余，得到原式逐点值域的实例。
    subst y
    subst s
    subst inventory
    subst remainder
    rw [he]
    exact hr.2 d hd hq
  exact ⟨domain, (fun _ _ => ⟨p.ship p514Start 0, hr.1⟩),
    (fun h _ => ⟨p.ship h.val 0, hn h⟩), rfl, fun _ hh => hh,
    fun _ => rfl⟩

theorem strictResult : ∀ m : P514Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p514Parameter)
      (p514Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  have hrows : ∀ x : (p514Candidate m).Raw p514Input,
      (p514Candidate m).feasible p514Input x →
      p514InformationFragment ((p514Candidate m).observe p514Input x) := by
    intro x hx
    exact p514RowsToInformation (m.observe p514Input x)
      (m.value p514Input x)
      (Bound.rowHolds m p514Input p514SourceRows x hx)
  -- 首发0且需求3/2时销量3/2，结转1/2、仓余1，参考规则在此发货−1/2。
  -- verified 已核验该完整规则的参考可行性及精确成本，并排除满足上述值域的所有提升。
  exact (verified.2.2.2.2.2.2 (p514Candidate m) hrows).2

end
#print axioms strictResult
