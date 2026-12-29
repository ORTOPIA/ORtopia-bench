import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 参数0对应q=1，p466Law对应λ=t=1及[0,1]均匀估值，公开Π为非负时间累计路径，π为其密度，反馈取λ=1截面，价格为1-π，零库存延续价值为0，目标为路径收入的精确积分。
-- ROWS: in_basic,in_unif,in_N,def_G,def_pi,con_G,con_pibounds,def_W,def_Qpi,con_info,con_boundary,def_Lstar,def_Jpath,obj
-- CAVEAT: 仅用有界均匀合法输入，库存演化逐样本几乎处处成立，信息等式允许每个时刻各有零测例外，原稿未指定的密度代表任取；若另设在线概率并取消该等式则反例不适用。

open MeasureTheory Set

abbrev PricingCompletion :=
  ModelJudge.Model (WholeReference.Input 0)
    (WholeReference.Plan 0) (WholeReference.Value 0)

def pricingRows (P : WholeReference.Plan 0)
    (v : WholeReference.Value 0) : Prop :=
  ∃ (Ω : Type) (ms : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := ms
    ∃ (μ : Measure Ω) (N Q : ℝ → Ω → ℕ)
      (b : ℝ → ℕ → ℝ → ℝ) (π : ℝ → ℝ),
      μ univ = 1 ∧
      (∀ᵐ w ∂μ, N 0 w = 0 ∧
        ∀ u z : ℝ, 0 ≤ u → u ≤ z → N u w ≤ N z w) ∧
      (∀ r s : ℝ, 0 ≤ r → r < s →
        (μ {w | N s w - N r w = 0}).toReal =
          Real.exp (-(s - r))) ∧
      (∀ l : ℝ, 0 < l → ∀ k : ℕ, ∀ r : ℝ, 0 ≤ r →
        b l k r ∈ Icc (0 : ℝ) 1) ∧
      (∀ l : ℝ, 0 < l → ∀ r : ℝ, 0 ≤ r → b l 0 r = 0) ∧
      (∀ s : ℝ, 0 ≤ s → π s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s : ℝ, 0 ≤ s → P s = P 0 + ∫ u in Icc 0 s, π u) ∧
      P 1 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        P s = -(∫ u in Icc s 1, π u) ∧ P s ∈ Icc (-(1-s)) 0) ∧
      (∀ᵐ w ∂μ, ∀ s ∈ Icc (0 : ℝ) 1,
        IntegrableOn (fun u => b 1 (Q u w) (1-u)) (Icc 0 s) volume ∧
        (Q s w : ℤ) = 1 -
          (N (1 * ∫ u in Icc 0 s, b 1 (Q u w) (1-u)) w : ℤ)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ∀ᵐ w ∂μ, π s = b 1 (Q s w) (1-s)) ∧
      v = some (∫ s in Icc (0 : ℝ) 1,
        1 * π s * ((1 - π s) + 0) * Real.exp (1 * P s))

def pricingCandidate (m : PricingCompletion) : PricingCompletion :=
  Bound.atInput m p466Law pricingRows

theorem pricingNecessary (P : WholeReference.Plan 0)
    (v : WholeReference.Value 0) (h : pricingRows P v) :
    p466Fragment P := by
  obtain ⟨Ω, ms, hrows⟩ := h
  letI : MeasurableSpace Ω := ms
  obtain ⟨μ, N, Q, b, π, hm, hn, hinc, hb, hb0, _, hg, _,
    ht, hq, hi, _⟩ := hrows
  refine ⟨Ω, ms, μ, N, Q, b 1, π, hm, ?_, ?_, ?_, hg, ?_, ?_, hi⟩
  · -- 泊松增量取r=0、s=1/2，零次概率为exp(-1/2)。
    have he : μ {w | N (1 / 2) w = 0} =
        μ {w | N (1 / 2) w - N 0 w = 0} := by
      apply measure_congr
      filter_upwards [hn] with w hw
      change (N (1 / 2) w = 0) = (N (1 / 2) w - N 0 w = 0)
      rw [hw.1, Nat.sub_zero]
    rw [he, hinc 0 (1 / 2) le_rfl (by norm_num), sub_zero]
  · intro k r hr
    exact (hb 1 zero_lt_one k r hr).1
  · exact hb0 1 zero_lt_one
  · intro s hs
    exact (ht s hs).1
  · -- λ=1使计时等于反馈积分，整数库存等式移项后得到自然数守恒式。
    filter_upwards [hn, hq] with w hw he
    refine ⟨hw.2, ?_⟩
    intro s hs
    obtain ⟨hint, hstock⟩ := he s hs
    refine ⟨hint, ?_⟩
    rw [one_mul] at hstock
    unfold p466Use
    omega

theorem strictResult : ∀ m : PricingCompletion,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model 0)
      (pricingCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified
  intro x hx
  exact pricingNecessary (m.observe p466Law x) (m.value p466Law x)
    (Bound.rowHolds m p466Law pricingRows x hx)

end
#print axioms strictResult
