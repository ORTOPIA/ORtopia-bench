import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: N=M=Δ=E=1，L=2，其余参数、初态和扰动为零；bus502Data 对应单点概率输入，bus502Policy 仅在时刻一派车，参考无限期总成本为 some 0；由循环车距、速度、交接和记账计算首次执行状态。
-- ROWS: sets,data_domains,disturbance_law,planned_motion,planned_load,passenger_laws,spatial_distance,state_and_physical_domain,active_headway_speed,active_pre_swap_recursion,execution_handover,spare_bookkeeping,availability,feasible_assignments,admissible_policies,infinite_horizon_objective
-- CAVEAT: 取 η=0，经过概率在半圈内为 1-d、外部为零，剩余密度为 2(1-r)；仅使用首次正执行及单点路径上的无时间反馈，未指定的连续插值、退班计费和其余目标解释均留给任意剩余模型。
abbrev Bus502Residual :=
  ModelJudge.Model (Input bus502Param) (Plan bus502Param)
    (WholeReference.Value bus502Param)

def bus502SourceH : ℝ := 2 / 2

def bus502SourceS : ℝ := 2 / 1

def bus502SourceV : ℝ := 1 * (1 - 0 * 0 * bus502SourceS)

def bus502SourceY (t : ℕ) : ℝ :=
  bus502SourceS * (1 - 1) + bus502SourceV * (t : ℝ)

def bus502SourceHead (x : ℝ) : ℝ :=
  bus502Coord x - bus502Coord x +
    2 * (if bus502Coord x < bus502Coord x then 1 else 0)

def bus502SourceSpeed (x : ℝ) : ℝ :=
  1 * (1 - 0 * 0 * bus502SourceHead x)

def bus502SourcePhi (q : ℝ) : ℝ := q * (2 - q)

def bus502SourceRows (p : Plan bus502Param)
    (_value : WholeReference.Value bus502Param) : Prop :=
  ∃ (π : State bus502Param → Fin 1 → Fin 1 → ℝ)
    (s : ℕ → State bus502Param)
    (z : ℕ → Fin 1 → Fin 1 → ℝ)
    (x y o a : ℝ),
    s 0 = bus502Initial ∧
    (∀ t m i, z t m i = (p t (s t)).replacement m i) ∧
    (∀ t m i, z t m i = π (s t) m i) ∧
    (∀ t m i, z t m i = 0 ∨ z t m i = 1) ∧
    x = bus502SourceY 0 - (s 0).delay 0 ∧
    y = x + bus502SourceSpeed x + 0 ∧
    o = max ((s 0).passengers 0 *
      (1 - bus502SourcePhi (bus502SourceSpeed x / bus502SourceH))) 0 +
      0 * bus502SourceHead x ∧
    a = (∑ m : Fin 1, z 0 m 0) * bus502SourceY 1 +
      (1 - ∑ m : Fin 1, z 0 m 0) * y ∧
    s 1 =
      { delay := fun _ => bus502SourceY 1 - a
        passengers := fun _ =>
          (1 - ∑ m : Fin 1, z 0 m 0) * o +
          (∑ m : Fin 1, z 0 m 0) * 0 * 0 * bus502SourceHead a
        left := fun _ =>
          if (∑ i : Fin 1, z 0 0 i) > 0 then
            ∑ i : Fin 1, z 0 0 i * (bus502SourceH / 1 + 0 * o)
          else max ((s 0).left 0 - 1) 0
        location := fun _ => ∑ i : Fin 1, z 0 0 i * y }

theorem bus502SourceToFragment (p : Plan bus502Param)
    (v : WholeReference.Value bus502Param)
    (h : bus502SourceRows p v) : bus502Fragment p := by
  obtain ⟨π, s, z, x, y, o, a, hs, hp, hg, hb, hx, hy, ho, ha, he⟩ := h
  have hhead : ∀ b : ℝ, bus502SourceHead b = 0 := by
    intro b
    simp [bus502SourceHead]
  have hv : ∀ b : ℝ, bus502SourceSpeed b = 1 := by
    intro b
    simp [bus502SourceSpeed]
  have hhalf : bus502SourceH = 1 := by
    norm_num [bus502SourceH]
  have hplan : ∀ t : ℕ, bus502SourceY t = (t : ℝ) := by
    intro t
    simp [bus502SourceY, bus502SourceV]
  refine ⟨fun b => π b 0 0, s, fun t => z t 0 0, y, o,
    hs, fun t => hp t 0 0, fun t => hg t 0 0,
    fun t => hb t 0 0, ?_, ?_, ?_⟩
  · rw [hy, hv, hx, hplan]
    rfl
  · rw [ho, hv, hhalf, hhead]
    rfl
  · simp only [bus502Single, hplan, Nat.cast_one] at ha
    rw [he]
    simp only [bus502Single, hplan, Nat.cast_one, hhalf, hhead, ha]

def bus502Candidate (m : Bus502Residual) : Bus502Residual :=
  Bound.atInput m bus502Data bus502SourceRows

theorem strictResult : ∀ m : Bus502Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model bus502Param)
      (bus502Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2.2 (bus502Candidate m)
  intro x hx
  exact bus502SourceToFragment (m.observe bus502Data x)
    (m.value bus502Data x)
    (Bound.rowHolds m bus502Data bus502SourceRows x hx)

end
#print axioms strictResult
