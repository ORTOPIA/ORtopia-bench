import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p190Data 的车号0、1对应原道1、3的两车，目标均为2，各道间隙集为{1}且κ恒为1；预评估按j+a取1、5，容量按相邻车道取2；公开方案为时长、动作、到达时刻，最小化延误总和加左右换道总数，参考值为1。
-- ROWS: f_input_vehicle,f_jminmax,f_chi,f_omega,f_sigma,f_eta,f_pi,f_must,f_gap_cap,f_delay_def,f_obj
-- CAVEAT: 仅特化到已验证的五车道输入，四个候选索引均合法；缺失邻车的位置以0占位，间距下界允许任意实数，保留严格距离比较，未把原稿的j+a改为实际换道方向；其余条件由任意剩余模型补全。

abbrev P190Residual :=
  ModelJudge.Model (Input p190Param) (Plan p190Param) (Value p190Param)

def p190Kappa (_ : Car p190Param) (_ : Action) : Int := 1

def p190NeighborPos (u : Option (Car p190Param)) : ℝ :=
  match u with
  | none => 0
  | some w => p190Data.position w

def p190OriginalRows (x : Plan p190Param) (z : Value p190Param) : Prop :=
  ∃ (lo hi : Car p190Param → Int)
    (chi sg et ok : Car p190Param → Action → Bool)
    (om : Car p190Param → Bool)
    (reqL reqF : Car p190Param → Action → ℝ),
    (∀ v : Car p190Param,
      (lo v ∈ p190Data.targets v ∧
        ∀ k ∈ p190Data.targets v, lo v ≤ k) ∧
      (hi v ∈ p190Data.targets v ∧
        ∀ k ∈ p190Data.targets v, k ≤ hi v) ∧
      (om v = true ↔ p190Data.changeSpeed ≤ p190Data.speed v) ∧
      ∀ a : Action, a ≠ 1 →
        let j := p190Data.lane v
        let l := p190Index v a
        let f := p190Data.immediateAhead v l
        let b := p190Data.immediateBehind v l
        (chi v a = true ↔
          (a = 0 ∧ j < lo v) ∨ (a = 2 ∧ hi v < j)) ∧
        (sg v a = true ↔
          (f = none ∨ reqL v a ≤ p190NeighborPos f - p190Data.position v) ∧
          (b = none ∨ reqF v a ≤ p190Data.position v - p190NeighborPos b)) ∧
        (et v a = true ↔
          ¬ ∃ (w : Car p190Param) (u : Action),
            u ≠ 1 ∧ p190Data.cav w = true ∧
            p190Data.road w = p190Data.road v ∧
            p190Index w u = l ∧
            p190Kappa w u = p190Kappa v a ∧
            p190Data.stopDistance w < p190Data.stopDistance v ∧
            ok w u = true) ∧
        (WholeReference.bit (ok v a) =
          if p190Data.cav v = true ∧ 1 ≤ l ∧
            l ≤ p190Data.lanes (p190Data.road v)
          then WholeReference.bit (chi v a) * WholeReference.bit (sg v a) *
            WholeReference.bit (om v) * WholeReference.bit (et v a) *
            (1 - WholeReference.bit (p190Data.prohibited v))
          else 0) ∧
        (p190Data.cav v = true → ok v a = true → indicator x v a = 1)) ∧
    ((1 - (if (2 : Int) = p190Data.lanes 0 then (1 : ℝ) else 0)) *
      (∑ v ∈ Finset.univ.filter (fun v : Car p190Param =>
        p190Data.road v = 0 ∧ p190Data.lane v = 2 + 1 ∧ p190Kappa v 2 = 1),
        indicator x v 2) +
     (1 - (if (2 : Int) = 1 then (1 : ℝ) else 0)) *
      (∑ v ∈ Finset.univ.filter (fun v : Car p190Param =>
        p190Data.road v = 0 ∧ p190Data.lane v = 2 - 1 ∧ p190Kappa v 0 = 1),
        indicator x v 0) ≤ 1) ∧
    z = (∑ v : Car p190Param,
      (x.arrival v - p190Data.stopDistance v / p190Data.speedLimit)) +
      ∑ v : Car p190Param, (indicator x v 0 + indicator x v 2)

theorem p190RowsNecessary (x : Plan p190Param) (z : Value p190Param)
    (h : p190OriginalRows x z) : p190Fragment x := by
  obtain ⟨lo, hi, chi, sg, et, ok, om, reqL, reqF, rows, _, _⟩ := h
  refine ⟨lo, hi, chi, sg, et, ok, om, reqL, reqF, ?_⟩
  intro v
  obtain ⟨hl, hh, hw, ha⟩ := rows v
  have hd : ∀ w : Car p190Param, p190Direction w ≠ 1 := by decide
  obtain ⟨hc, hs, he, hp, hm⟩ := ha (p190Direction v) (hd v)
  refine ⟨hl, hh, hc, hw, ?_, ?_, hp, hm⟩
  · -- 原道1加0得1，原道3加2得5，两个方向均无前后车。
    have hn : ∀ w : Car p190Param,
        p190Data.immediateAhead w (p190Index w (p190Direction w)) = none ∧
        p190Data.immediateBehind w (p190Index w (p190Direction w)) = none := by
      decide
    simpa only [(hn v).1, (hn v).2, p190NeighborPos] using hs
  · -- 所有候选间隙编号为1，消去恒真的编号比较，仍遍历两车的全部换道动作。
    simpa only [p190Kappa, eq_self_iff_true, true_and] using he

def p190Candidate (m : P190Residual) : P190Residual :=
  Bound.atInput m p190Data p190OriginalRows

theorem strictResult : ∀ m : P190Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p190Param)
      (p190Candidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2.2.2 (p190Candidate m)
  intro x hx
  exact p190RowsNecessary (m.observe p190Data x) (m.value p190Data x)
    (Bound.rowHolds m p190Data p190OriginalRows x hx)

end
#print axioms strictResult
