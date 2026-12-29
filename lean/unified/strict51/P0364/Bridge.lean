import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 四节点十二条单位有向道路取 p364Input，起点为全部节点，区域按 group 划分，入路按 dst 筛选，单轨迹到达由 journeys 首段读取，恒一策略为 p364Policy，参考仅第二秒末采样得 1/2，原稿将两秒末各区域入路排队之和除以 1×2×2。
-- ROWS: f_regions,f_inout,f_init,f_counts,f_G,f_Fin,f_Q_update,f_accounting,f_nonneg,f_obj,f_obj_sample,f_no_intersection_avg
-- CAVEAT: 车辆用自然数编号，在途集合记录车辆和剩余秒数，计数取非负整数，减法在整数中解释；仅特化单个正概率样本，未规定的车辆排序及其余策略、信号和隐藏变量均留给任意补全。

open scoped BigOperators

abbrev P364Residual :=
  ModelJudge.Model (Input p364Params) (Plan p364Params) (Value p364Params)

def p364FrozenRows (_π : Plan p364Params) (z : Value p364Params) : Prop :=
  ∃ q m occ : Fin 3 → Edge p364Params → ℕ,
  ∃ moving : Fin 3 → Edge p364Params → Finset (ℕ × ℕ),
  ∃ fin rel : Fin 2 → Edge p364Params → ℕ,
  ∃ g d : Fin 3 → ℕ,
  ∃ b : Fin 3 → Node p364Params → ℕ,
    (∀ e, q 0 e = 0 ∧ m 0 e = 0) ∧
    (∀ o, b 0 o = 0) ∧
    g 0 = 0 ∧ d 0 = 0 ∧
    (∀ t e, m t e = (moving t e).card ∧
      occ t e = q t e + m t e) ∧
    (∀ t : Fin 2, ∀ e,
      fin t e = ((moving t.castSucc e).filter (fun w => w.2 ≤ 1)).card) ∧
    (∀ t : Fin 2, ∀ e,
      (q t.succ e : ℤ) =
        (q t.castSucc e : ℤ) + (fin t e : ℤ) - (rel t e : ℤ)) ∧
    (∀ t : Fin 2,
      g t.succ = g t.castSucc + ∑ o, p364Arrivals t o) ∧
    (∀ t, g t = d t + (∑ e, occ t e) + ∑ o, b t o) ∧
    z = ((∑ t : Fin 2, p364Total (q t.succ) : ℕ) : ℝ) /
      ((p364Params.episodes * p364Params.agents * p364Params.seconds : ℕ) : ℝ)

theorem p364RowsImplyFragment (π : Plan p364Params) (z : Value p364Params)
    (h : p364FrozenRows π z) : p364Fragment z := by
  obtain ⟨q, m, occ, moving, fin, rel, g, d, b,
    hi, _, hg, _, hc, hf, hq, hn, ha, hz⟩ := h
  refine ⟨q, m, moving 0, fin 0, rel 0, occ 2, g, d 2, b 2,
    hi, fun e => (hc 0 e).1, fun e => hf 0 e, ?_,
    fun e => (hc 2 e).2, hg, hn 0, hn 1, ha 2, ?_⟩
  · intro e
    -- 第零秒的整数队列守恒移项后，两端均为自然数之和。
    have he : (q 1 e : ℤ) + (rel 0 e : ℤ) =
        (q 0 e : ℤ) + (fin 0 e : ℤ) :=
      eq_sub_iff_add_eq.mp (hq 0 e)
    exact_mod_cast he
  · -- 唯一轨迹的两个评估下标依次对应状态一和状态二。
    change z = ((∑ t : Fin 2, p364Total (q t.succ) : ℕ) : ℝ) /
      ((4 : ℕ) : ℝ) at hz
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hz
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hz
    norm_num at hz
    rw [Nat.cast_add]
    exact hz

def p364Candidate (m : P364Residual) : P364Residual :=
  Bound.atInput m p364Input p364FrozenRows

theorem strictResult : ∀ m : P364Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p364Params)
      (p364Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2 (p364Candidate m)
  intro x hx
  exact p364RowsImplyFragment (m.observe p364Input x) (m.value p364Input x)
    (Bound.rowHolds m p364Input p364FrozenRows x hx)

end
#print axioms strictResult
