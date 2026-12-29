import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: freightInput460 对应三站两日确定货单，公开策略为逐状态装载矩阵；按班次求最早到达、按线路求最短里程，次晨转交费随后续价值折现，目标为初态策略价值的最大值。
-- ROWS: action_sets,initial_state,reachable_states,promised_day,earliest_arrival,next_morning_inventory,outsourcing_rule,demand_merge_transition,shortest_distance,delivered_quantity,delivery_reward,next_outsource_cost,policy_value,objective
-- CAVEAT: 仅特化到首单在支持内、每天目录只有空安排的合法实例；以正运力对应开班，异站线路均有限，未指定的装载矩阵环境域和其他隐藏条件由剩余模型保留。

abbrev FreightModel460 :=
  ModelJudge.Model (Input freightP460) (Plan freightP460) (Value freightP460)

def freightCatalogPolicy460 (π : Plan freightP460) : Prop :=
  ∀ s, π s ∈ freightInput460.catalog (freightInput460.day s)

theorem freightCatalogUnique460 (π : Plan freightP460)
    (h : freightCatalogPolicy460 π) : π = freightPlan460 := by
  funext s
  have hs : π s ∈ ({freightZero460} : Finset (PhysicalFreight.Move freightP460)) :=
    h s
  exact Finset.mem_singleton.mp hs

-- 偶日所有班次运力为零，奇日库存为零；目录唯一项在两个状态都物理可行。
theorem freightCatalogExact460 (π : Plan freightP460) :
    freightCatalogPolicy460 π ↔
      ∀ s, PhysicalFreight.actionOK freightInput460 s (π s) := by
  constructor
  · intro h
    rw [freightCatalogUnique460 π h]
    exact freightAction460
  · intro h s
    exact (h s).1

def freightRawMorning460 (π : Plan freightP460)
    (s : PhysicalFreight.S freightP460)
    (j d : PhysicalFreight.I freightP460)
    (l : PhysicalFreight.Day freightP460) : ℕ :=
  if j ≠ d then
    freightStock460 s j d l - (∑ k, π s j k d l) +
      (∑ i, π s i j d l)
  else 0

def freightRawOut460 (w : FreightLift460) (π : Plan freightP460)
    (s : PhysicalFreight.S freightP460)
    (j d : PhysicalFreight.I freightP460)
    (l : PhysicalFreight.Day freightP460) : ℕ :=
  (if 0 < freightRawMorning460 π s j d l ∧
      freightDue460 s l + (freightInput460.threshold : ℤ) ≤
        (w.arrival s j d : ℤ)
    then 1 else 0) * freightRawMorning460 π s j d l

def freightRawTransition460 (w : FreightLift460) (π : Plan freightP460)
    (s : PhysicalFreight.S freightP460)
    (o : PhysicalFreight.O freightP460) : PhysicalFreight.Cargo freightP460 :=
  fun j d l =>
    freightRawMorning460 π s j d l - freightRawOut460 w π s j d l +
      freightInput460.manifest (freightNext460 s) o j d l

def freightRawRevenue460 (π : Plan freightP460)
    (s : PhysicalFreight.S freightP460) : ℝ :=
  ∑ d, ∑ l, ((∑ i, π s i d d l : ℕ) : ℝ) *
    (freightInput460.unitRevenue - freightInput460.lateCost *
      (((s.val : ℤ) - freightDue460 s l).toNat : ℝ))

def freightRawCost460 (w : FreightLift460) (π : Plan freightP460)
    (s : PhysicalFreight.S freightP460) : ℝ :=
  freightInput460.outCost *
    (∑ j, ∑ d, ∑ l, w.miles j d * (freightRawOut460 w π s j d l : ℝ))

-- 货单只有一个结果，首日无留货，按始发站及放货日筛选后的库存就是 manifest 0 0。
-- 取两个代表日，ρ(d,l)=l，故 freightDue460 保留承诺日公式的两个整数模项。
-- 每一异站对均可等待到奇日直达，最小到达日由可行行程及其下界共同刻画。
-- 线路的有限边恰为某日有正运力的异站边，flatPath 逐边扣减实际长度。
structure FreightSourceRows460 (π : Plan freightP460) (v : ℝ)
    (w : FreightLift460) (initialValues : Plan freightP460 → ℝ) : Prop where
  admissible : ∀ s, PhysicalFreight.actionOK freightInput460 s (π s)
  initialSeen : w.seen 0 (freightInput460.manifest 0 0)
  arrivalMin : ∀ s, freightSeen460 w s → ∀ j d, j ≠ d →
    freightTrip460 (s.val + 1) j d (w.arrival s j d) ∧
      ∀ u, freightTrip460 (s.val + 1) j d u → w.arrival s j d ≤ u
  distanceMin : ∀ j d,
    (∃ zs, PhysicalFreight.flatPath freightInput460 zs j d (w.miles j d)) ∧
      ∀ zs c, PhysicalFreight.flatPath freightInput460 zs j d c →
        w.miles j d ≤ c
  closedUnderActions : ∀ s, freightSeen460 w s →
    ∀ a : Plan freightP460,
      PhysicalFreight.actionOK freightInput460 s (a s) →
      ∀ o, w.seen (freightNext460 s) (freightRawTransition460 w a s o)
  evaluation : ∀ s, freightSeen460 w s →
    freightOriginalWorth460 w s =
      freightRawRevenue460 π s + freightInput460.discount *
        ((∑ o : PhysicalFreight.O freightP460,
          freightInput460.mass (freightNext460 s) o *
            w.worth (freightNext460 s) (freightRawTransition460 w π s o)) -
          freightRawCost460 w π s)
  initialValue : initialValues π = w.worth 0 (freightInput460.manifest 0 0)
  maximum : (∃ a, freightCatalogPolicy460 a ∧ v = initialValues a) ∧
    ∀ a, freightCatalogPolicy460 a → initialValues a ≤ v

def freightSourceGraph460 (π : Plan freightP460) (v : Value freightP460) : Prop :=
  ∃ (w : FreightLift460) (initialValues : Plan freightP460 → ℝ),
    FreightSourceRows460 π v w initialValues

-- 先由目录唯一性把目标的最大化见证归约为公开策略，再将实际装载代入各项。
-- 初态一托未装车，次日最早到达不早于承诺日加一，转交量为一。
-- 清除后并入确定货单，两个早晨交替，收入均为零，次晨费用依次为一和零。
theorem freightSourceNecessary460 (π : Plan freightP460) (v : Value freightP460)
    (h : freightSourceGraph460 π v) (hp : π = freightPlan460) :
    ∃ w : FreightLift460, FreightFragment460 w v := by
  obtain ⟨w, vals, rows⟩ := h
  subst π
  obtain ⟨a, ha, hv⟩ := rows.maximum.1
  rw [freightCatalogUnique460 a ha] at hv
  refine ⟨w, ?_⟩
  refine ⟨rows.initialSeen, rows.arrivalMin, rows.distanceMin, ?_, ?_, ?_⟩
  · intro s hs o
    exact rows.closedUnderActions s hs freightPlan460 (rows.admissible s) o
  · intro s hs
    exact rows.evaluation s hs
  · exact hv.trans rows.initialValue

def freightCandidate460 (m : FreightModel460) : FreightModel460 :=
  Bound.atInput m freightInput460 freightSourceGraph460

theorem strictResult : ∀ m : FreightModel460,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model freightP460)
      (freightCandidate460 m) := by
  intro m
  apply PlanGraph.Strict.refuted_iff.mpr
  apply verified.2.2 (freightCandidate460 m)
  intro x hx hp
  have hr := Bound.rowHolds m freightInput460 freightSourceGraph460 x hx
  exact freightSourceNecessary460 (m.observe freightInput460 x)
    (m.value freightInput460 x) hr hp

end
#print axioms strictResult
