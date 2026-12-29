import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: necessary
-- IDS: c_act, c_rsvc, c_bhi
-- CLAIM: 取一个起终点对、一列预留车厢列车、四种货类、两个端点，激活额度为1。
-- 参考模型接受该输入，预留一节车厢且每类承运1的方案可行，收益为12。
-- 原式三条约束推出该列车总货量至多为3，故任何忠实满足这些约束的模型均不等价。
-- LINK: c_rsvc 原样对全部起终点对和货类的服务记录求和，c_act 逐项限制货量，
-- c_bhi 将车厢数限制在3以内。证明允许车厢数和服务记录任意存在量化，
-- 甚至无需它们与公开方案的对应坐标相等，因此排除了所有可能的原模型提升。
-- 见证属于公开输入域，四类到达资格均为真，原稿共享到达标志可统一取1。
-- 该判定不依赖到达标志的索引差异、目标函数的装卸费符号或其他原稿约束。

open WholeReference
open scoped BigOperators

set_option maxHeartbeats 2000000

abbrev freightSize353 : Parameter := ⟨1, 1, 4, 2⟩

noncomputable def freightInput353 : Input freightSize353 where
  mode := fun _ => 2
  belongs := fun _ _ => true
  role := fun s => if s.val = 0 then 0 else 2
  endpoint := fun _ _ => true
  price := fun _ => 5
  requested := fun _ _ => 1
  stationCap := fun _ => 4
  trainCap := fun _ => 4
  coachCap := 4
  sectionCap := fun _ _ => 4
  handling := fun _ => 4
  eligible := fun _ _ => true
  handlingCost := 1
  distanceCost := fun _ => 0
  coachCost := 0
  dedicatedCost := fun _ => 0
  rejectCost := fun _ => 0
  waitCost := 0
  fixedLength := fun _ => 1
  sectionLength := fun _ _ => 0
  release := fun _ => 0
  fixedStart := fun _ => 1
  dwell := fun _ _ => 1
  fixedDuration := fun _ => 1
  handleTime := 1
  sectionTime := fun _ _ => 0
  deadline := fun _ => 4
  bigM := 1

noncomputable def freightPlan353 : Plan freightSize353 where
  quantity := fun _ _ _ => 1
  coaches := fun _ => 1
  runs := fun _ => 0
  assigned := fun _ _ _ => 1
  visits := fun _ _ _ _ => 0
  arc := fun _ _ _ _ _ => 0
  departure := fun _ => 0
  sequence := fun _ _ _ _ => 0

-- 保留原式的求和作用域及自然数车厢数，将两个辅助数组作存在量化。
def freightClauses353 {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  ∃ (beta : Fin p.train → ℕ)
    (delta : Fin p.od → Fin p.train → Fin p.cargo → ℝ),
    (∀ y k r, x.quantity y k r ≤ d.bigM * delta y k r) ∧
    (∀ k, d.mode k = (2 : ℝ) / 1 →
      (∑ y : Fin p.od, ∑ r : Fin p.cargo, delta y k r) ≤ (beta k : ℝ)) ∧
    (∀ k, (beta k : ℝ) ≤ (3 : ℝ) / 1)

theorem freightSum353 {n : ℕ} (c : ℝ) (f g : Fin n → ℝ)
    (h : ∀ i, f i ≤ c * g i) :
    (∑ i, f i) ≤ c * (∑ i, g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, mul_add]
    exact add_le_add (h 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

-- 对任意规模的原式片段，消去服务记录及车厢数后得到总货量上界。
theorem freightBound353 {p : Parameter} {d : Input p} {x : Plan p}
    (h : freightClauses353 d x) (k : Fin p.train)
    (hk : d.mode k = (2 : ℝ) / 1) (hm : 0 ≤ d.bigM) :
    (∑ y : Fin p.od, ∑ r : Fin p.cargo, x.quantity y k r) ≤
      d.bigM * 3 := by
  obtain ⟨beta, delta, hact, hsvc, hhi⟩ := h
  calc
    (∑ y : Fin p.od, ∑ r : Fin p.cargo, x.quantity y k r)
        ≤ d.bigM * (∑ y : Fin p.od, ∑ r : Fin p.cargo, delta y k r) := by
          apply freightSum353
          intro y
          apply freightSum353
          intro r
          exact hact y k r
    _ ≤ d.bigM * 3 := by
      apply mul_le_mul_of_nonneg_left _ hm
      exact (hsvc k hk).trans (by simpa only [div_one] using hhi k)

theorem freightAccepted353 :
    (model freightSize353).accepts freightInput353 := by
  have hrole (s : Fin freightSize353.station) :
      freightInput353.role s = 0 ∨ freightInput353.role s = 2 := by
    by_cases hs : s.val = 0 <;> simp [freightInput353, hs]
  have htwo (f : Fin freightSize353.station → ℝ) :
      (∑ s, f s) = f 0 + f 1 := by
    exact Fin.sum_univ_two f
  refine ⟨?_, ?_, ?_⟩
  · norm_num [trainData, freightInput353, freightSize353, Fin.sum_univ_succ]
  · refine ⟨?_, ?_⟩
    · intro s
      rcases hrole s with hs | hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inr (hs.trans (div_one (2 : ℝ)).symm)
    · intro y
      refine ⟨?_, ?_, ?_⟩
      · rw [htwo]
        norm_num [freightInput353, freightSize353]
      · rw [htwo]
        norm_num [freightInput353, freightSize353]
      · intro s hs
        rcases hrole s with he | he <;> rw [he] at hs <;> norm_num at hs
  · norm_num [deadlineData, freightInput353, freightSize353]

theorem freightFeasible353 :
    (model freightSize353).feasible freightInput353 freightPlan353 := by
  have hc : coachDomain freightSize353 freightInput353 freightPlan353 := by
    intro k _
    refine ⟨⟨1, ?_⟩, ?_⟩ <;> norm_num [freightPlan353]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [demandLimit, selectedLoad, stationCapacity, trainCapacity,
      handlingCapacity, fixedAvailability, fixedDeadline, coachLink,
      coachLimit, coachLoad, dedicatedUse, dedicatedAvailability,
      originFlow, destinationFlow, incomingVisit, outgoingVisit,
      stationOrder, dedicatedDeadline, sectionLoad, quantityDomain,
      assignmentDomain, routeDomains, departureDomain, orderDomain,
      odEligibility, timeEligibility, inactiveCoordinates,
      freightInput353, freightPlan353, freightSize353, Fin.sum_univ_succ]

theorem freightValue353 :
    (model freightSize353).value freightInput353 freightPlan353 = 12 := by
  change netProfit freightSize353 freightInput353 freightPlan353 = 12
  norm_num [netProfit, freightInput353, freightPlan353, freightSize353,
    Fin.sum_univ_succ]

theorem freightExcluded353 :
    ¬ freightClauses353 freightInput353 freightPlan353 := by
  intro h
  have hb := freightBound353 h 0
    (by norm_num [freightInput353]) (by norm_num [freightInput353])
  norm_num [freightInput353, freightPlan353, freightSize353,
    Fin.sum_univ_succ] at hb

theorem verified :
    (model freightSize353).accepts freightInput353 ∧
    (model freightSize353).feasible freightInput353 freightPlan353 ∧
    (model freightSize353).value freightInput353 freightPlan353 = 12 ∧
    PlanGraph.Reachable (model freightSize353)
      freightInput353 freightPlan353 12 ∧
    ∀ m : ModelJudge.Model (Input freightSize353)
        (Plan freightSize353) (Value freightSize353),
      (∀ z : m.Raw freightInput353, m.feasible freightInput353 z →
        freightClauses353 freightInput353 (m.observe freightInput353 z)) →
      (∀ v : Value freightSize353,
        ¬ PlanGraph.Reachable m freightInput353 freightPlan353 v) ∧
      ¬ PlanGraph.Equivalent (model freightSize353) m := by
  have href : PlanGraph.Reachable (model freightSize353)
      freightInput353 freightPlan353 12 :=
    ⟨freightPlan353, freightFeasible353, rfl, freightValue353⟩
  refine ⟨freightAccepted353, freightFeasible353, freightValue353, href, ?_⟩
  intro m hfaith
  have hnone : ∀ v : Value freightSize353,
      ¬ PlanGraph.Reachable m freightInput353 freightPlan353 v := by
    rintro v ⟨z, hz, hobs, _⟩
    have hfrag := hfaith z hz
    rw [hobs] at hfrag
    exact freightExcluded353 hfrag
  refine ⟨hnone, ?_⟩
  intro heq
  exact hnone 12
    ((heq.2 freightInput353 freightAccepted353 freightPlan353 12).mp href)
#check _root_.verified
#print axioms verified
