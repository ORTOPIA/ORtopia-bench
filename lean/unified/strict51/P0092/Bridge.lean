import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: 沿用 adjData 仅将 cT 改为1，adjPlan 公开方向、班次、路线阶段、控制时刻及车号；零基站车号加一对应原稿，双向运行5秒，停站25秒，原稿逐弧扣除停站，参考按出发时差计费，均最大化负总费用。
-- ROWS: f_constants,f_counts,f_control,f_data_nonneg,f_route_def,f_route_choice,f_eta_link,f_tau_recursion,f_events,f_CW,f_CE,f_CD,f_CT,f_Kshort,f_CS,f_C,f_objective
-- CAVEAT: 阻断为原站10与11之间，阶段路线取参考对应路径，正常轨迹按控制时刻展开，需求全时域为零；库存任意，不使用可用时刻第二分支及其自由指代，分离仅依赖正时间单价下逐弧计费差异。

abbrev RailResidual := ModelJudge.Model (Input ()) (Plan ()) (Value ())

def railData : Input () := { adjData with timeCost := 1 }

-- 时间单价不参与输入接受条件、调度、车辆、客流回放或终止条件。
theorem railAccepted : (WholeReference.model ()).accepts railData := by
  exact adjAccepted

theorem railFeasible : (WholeReference.model ()).feasible railData adjRun := by
  apply (adjFeasibleBridge railData adjRun).mpr
  exact (adjFeasibleBridge adjData adjRun).mp adjFeasible

-- 事件 j 对应原稿求和中的弧 (j,j+1)，末次访问没有后继。
def railMoves (s : Table) : Finset Event :=
  (adjEvents s).filter (fun e =>
    e.2 + 1 < (adjPath s e.1).length ∧
    adjSite s e.1 e.2 ≠ adjSite s e.1 (e.2 + 1))

-- 双向30条有向弧，站号采用零基表示。
def railArc (a b : ℕ) : Prop :=
  a < 16 ∧ b < 16 ∧ (a + 1 = b ∨ b + 1 = a)

theorem railArcActual {t : Train} {j : ℕ}
    (ht : t ∈ adjTrains adjTable)
    (hj : j + 1 < (adjPath adjTable t).length) :
    railArc (adjSite adjTable t j) (adjSite adjTable t (j + 1)) := by
  have hi : j < (adjPath adjTable t).length := by omega
  rw [adjSiteFormula ht hi, adjSiteFormula ht hj]
  rw [adjLength ht] at hj
  rcases adjFour ht with rfl | rfl | rfl | rfl <;>
    simp [railArc, adjIndex, adjLen] at hj ⊢ <;> omega

theorem railMovesPositive :
    0 < ((railMoves adjTable).card : ℝ) := by
  apply Nat.cast_pos.mpr
  apply Finset.card_pos.mpr
  refine ⟨((true, 0), 0), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · apply Finset.mem_biUnion.mpr
    refine ⟨(true, 0), (adjMember _).mpr (by decide), ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by
      change 0 < 6
      decide), rfl⟩
  · change 1 < 6
    decide
  · change (10 : ℕ) ≠ 11
    decide

-- 参考时间公式在每条实际行驶弧上的出发时差为5+25。
theorem railReferenceStep {e : Event} (h : e ∈ railMoves adjTable) :
    adjTime railData adjTable (e.1, e.2 + 1) -
      adjTime railData adjTable e = 30 := by
  rcases e with ⟨t, j⟩
  obtain ⟨he, hj, _⟩ := Finset.mem_filter.mp h
  obtain ⟨ht, hi⟩ := adjEventMember he
  change j + 1 < (adjPath adjTable t).length at hj
  change adjTime adjData adjTable (t, j + 1) -
    adjTime adjData adjTable (t, j) = 30
  rw [adjTimeFormula ht hj, adjTimeFormula ht hi, Nat.cast_add, Nat.cast_one]
  ring

theorem railReferenceValue :
    (WholeReference.model ()).value railData adjRun =
      -(((railMoves adjTable).card : ℝ) * 30) := by
  rw [adjCostBridge]
  change -adjCost railData adjTable adjZero adjZero = _
  have hw : railData.waitingCost = 0 := rfl
  have he : railData.energyPrice = 0 := rfl
  have hd : railData.distanceCost = 0 := rfl
  have ht : railData.timeCost = 1 := rfl
  have hs : railData.shortCost = 0 := rfl
  simp only [adjCost, hw, he, hd, ht, hs, zero_mul, zero_div,
    zero_add, one_mul, ite_self, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_filter]
  change -(Finset.sum (railMoves adjTable) (fun e =>
    adjTime railData adjTable (e.1, e.2 + 1) -
      adjTime railData adjTable e)) = _
  have hsum :
      Finset.sum (railMoves adjTable) (fun e =>
        adjTime railData adjTable (e.1, e.2 + 1) -
          adjTime railData adjTable e) =
      Finset.sum (railMoves adjTable) (fun _ => (30 : ℝ)) := by
    apply Finset.sum_congr rfl
    intro e h
    exact railReferenceStep h
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

-- 原稿弧域独立按相邻站定义，再证明该计划上两个求和域一致。
open scoped Classical in
def railSourceMoves (s : Table) : Finset Event :=
  (adjEvents s).filter (fun e =>
    e.2 + 1 < (adjPath s e.1).length ∧
    railArc (adjSite s e.1 e.2) (adjSite s e.1 (e.2 + 1)))

open scoped Classical in
theorem railSameMoves :
    railSourceMoves adjTable = railMoves adjTable := by
  ext e
  rcases e with ⟨t, j⟩
  rw [railSourceMoves, railMoves, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨he, hj, ha⟩
    refine ⟨he, hj, ?_⟩
    unfold railArc at ha
    omega
  · rintro ⟨he, hj, _⟩
    exact ⟨he, hj, railArcActual (adjEventMember he).1 hj⟩

-- 每方向班次数为公开列表长度，初始返回数为1。
-- 返回、短折返、全线路线集合各取相应阶段的给定路径。
-- 原稿控制访问序号仍可从全部合法访问中选择。
def railTrack (s : Table) (tau : Train → ℕ → ℝ) : Prop :=
  ∀ t ∈ adjTrains s,
    ((adjJob s t).phase = .initial ↔
      t.2 < (railData.earliest t.1).length) ∧
    (∃ j, j < (adjPath s t).length ∧
      adjSite s t j = (if t.1 then 10 else 9) ∧
      tau t j = (adjJob s t).eta) ∧
    (∀ j, j + 1 < (adjPath s t).length →
      tau t (j + 1) = tau t j +
        (if adjSite s t j = adjSite s t (j + 1)
         then (180 : ℝ) + 25
         else railData.running
           (decide (adjSite s t j < adjSite s t (j + 1)))
           (adjLeg (adjSite s t j) (adjSite s t (j + 1))) + 25))

def railTimeSum (s : Table) (tau : Train → ℕ → ℝ) : ℝ :=
  Finset.sum (railSourceMoves s) (fun e =>
    tau e.1 (e.2 + 1) - 25 - tau e.1 e.2)

-- 其余四项的积分、能耗和、距离和及短折返计数允许任意补全。
-- 它们的单价均为零，放宽内部计算仍保留精确目标。
def railRows (p : Plan ()) (v : Value ()) : Prop :=
  ∃ (tau : Train → ℕ → ℝ)
    (waitArea energySum distanceSum : ℝ) (shortCount : ℕ),
    railTrack p.timetable tau ∧
    v = -(railData.waitingCost / 3600 * waitArea +
      railData.energyPrice * energySum +
      railData.distanceCost * distanceSum +
      railData.timeCost * railTimeSum p.timetable tau +
      railData.shortCost * (shortCount : ℝ))

-- 任意满足原稿递推的隐藏时刻均给出同一逐弧时间费用。
-- 每条行驶弧的被加数为 (tau_j + (5+25)) - 25 - tau_j = 5。
theorem railSourceStep (tau : Train → ℕ → ℝ)
    (htrack : railTrack adjTable tau)
    {e : Event} (h : e ∈ railMoves adjTable) :
    tau e.1 (e.2 + 1) - 25 - tau e.1 e.2 = 5 := by
  rcases e with ⟨t, j⟩
  obtain ⟨he, hj, hn⟩ := Finset.mem_filter.mp h
  have ht := (adjEventMember he).1
  change j + 1 < (adjPath adjTable t).length at hj
  change adjSite adjTable t j ≠ adjSite adjTable t (j + 1) at hn
  have hstep := (htrack t ht).2.2 j hj
  rw [if_neg hn] at hstep
  change tau t (j + 1) = tau t j + (5 + 25) at hstep
  change tau t (j + 1) - 25 - tau t j = 5
  rw [hstep]
  ring

theorem railSourceValue (v : Value ()) (h : railRows adjPlan v) :
    v = -(((railMoves adjTable).card : ℝ) * 5) := by
  obtain ⟨tau, w, e, d, k, htrack, hv⟩ := h
  change railTrack adjTable tau at htrack
  have hsum : railTimeSum adjTable tau =
      ((railMoves adjTable).card : ℝ) * 5 := by
    unfold railTimeSum
    rw [railSameMoves]
    calc
      _ = Finset.sum (railMoves adjTable) (fun _ => (5 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact railSourceStep tau htrack ha
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  change v = -((0 : ℝ) / 3600 * w + 0 * e + 0 * d +
    1 * railTimeSum adjTable tau + 0 * (k : ℝ)) at hv
  simpa only [hsum, zero_div, zero_mul, zero_add, one_mul, add_zero] using hv

def railCandidate (m : RailResidual) : RailResidual :=
  Bound.atInput m railData railRows

-- 公开图上比较同一输入、同一计划、同一精确收益。
-- 即使原稿能以另一收益实现该计划，也不能恢复参考图中的这一点。
theorem railGraphSeparation (m : RailResidual) :
    ¬ PlanGraph.Equivalent (WholeReference.model ()) (railCandidate m) := by
  intro heq
  have hr : PlanGraph.Reachable (WholeReference.model ()) railData adjPlan
      (-(((railMoves adjTable).card : ℝ) * 30)) :=
    ⟨adjRun, railFeasible, rfl, railReferenceValue⟩
  obtain ⟨x, hx, hp, hv⟩ :=
    (heq.2 railData railAccepted adjPlan
      (-(((railMoves adjTable).card : ℝ) * 30))).mp hr
  have h := Bound.rowHolds m railData railRows x hx
  change m.observe railData x = adjPlan at hp
  change m.value railData x = -(((railMoves adjTable).card : ℝ) * 30) at hv
  rw [hp, hv] at h
  have he := railSourceValue _ h
  have hn := railMovesPositive
  linarith

theorem strictResult : ∀ m : RailResidual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ()) (railCandidate m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  exact railGraphSeparation m

end
#print axioms strictResult
