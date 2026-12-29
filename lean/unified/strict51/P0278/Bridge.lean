import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: p278Data 对应两厂两车一单一批，策略按释放历史提交访问表，公开全部访问及取货时段，隐藏承诺依据、栈和完成时刻。独立空访问方案目标为四，车零先空访再取送的方案目标为二。
-- ROWS: data_consistency,data_domains,decision_domains,policy_law,history_law,causality,release_slot,event_once,event_factory,service_duration,route_timing,pickup_timing,dock_range,dock_nonoverlap,stack_law,stack_load,completion,parent_completion,late_law,mileage_law,boundaries,admissible_law,objective
-- CAVEAT: 原稿未定义动作编码及逐期满足关系。分别核验完整有限表承诺和仅由批次事件生成访问两种口径，前者允许独立空访问，后者由参考允许首访为空得到反向反例。不推断其他未指定动作空间均不等价。

open scoped BigOperators

abbrev P278Model :=
  ModelJudge.Model (Input p278Size) (Plan p278Size) (Value p278Size)

abbrev P278Table := P278Booking p278Size
abbrev P278State := Option P278Table

-- 两种动作解释共享原稿输入域，释放时刻没有额外上界。
def p278InputLaw (d : Input p278Size) : Prop :=
  (∀ l, 0 < d.qty l ∧ 0 ≤ d.release l ∧
    0 ≤ d.loadTime l ∧ 0 ≤ d.unloadTime l) ∧
  (∀ o, 0 < d.parentQty o ∧ 0 ≤ d.deadline o ∧
    (∑ l, if d.parent l = o then d.qty l else 0) = d.parentQty o) ∧
  (∀ t, 0 < d.capacity t ∧ 0 ≤ d.available t) ∧
  (∀ i, 0 < d.docks i) ∧
  (∀ i j, 0 ≤ d.travel i j ∧ 0 ≤ d.distance i j) ∧
  0 ≤ d.setup ∧ 0 ≤ d.penalty

theorem p278InputLawProof : p278InputLaw p278Data := by
  obtain ⟨hr, ho, ht, hi, hp⟩ := p278OriginalInput
  obtain ⟨hl, hc, hg, hd, hq⟩ := hr
  refine ⟨?_, ?_, fun t => ⟨hq t, ht t⟩, hi, hd, hg, hp⟩
  · intro l
    obtain ⟨q, a, b, r, _⟩ := hl l
    exact ⟨q, r, a, b⟩
  · intro o
    exact ⟨(ho o).1, (ho o).2, (hc o).2⟩

-- none 表示尚无承诺，作为动作时表示保持旧表。
-- some b 表示提交完整的更新后承诺表。
def p278StateRoutes : P278State → Plan p278Size
  | none => fun _ => []
  | some b => b.routes

def p278HasSlot (s : P278State) (l : Lot p278Size) (h : Nat) : Prop :=
  ∃ t v, v ∈ p278StateRoutes s t ∧ Event.pickup l h ∈ v.events

def p278HasEvent (b : P278Table) : Prop :=
  ∃ t v, v ∈ b.routes t ∧ v.events ≠ []

-- 已开始的访问在原位置完整保留。新建或调整的服务不得回填过去。
def p278Preserve (n : Nat) (old new : P278State) : Prop :=
  ∀ (t : Truck p278Size) (i : Nat) (v : Visit p278Size),
    ((p278StateRoutes old t).get? i = some v →
      v.start < (n : ℝ) * 600 →
      (p278StateRoutes new t).get? i = some v) ∧
    ((p278StateRoutes new t).get? i = some v →
      (p278StateRoutes old t).get? i = some v ∨
      (n : ℝ) * 600 ≤ v.start)

-- 对自然数 h，释放时刻除以六百不超过 h 等价于原上取整界。
-- 未沿用原取货时段和承诺依据时，重新检查本期释放及承诺条件。
def p278EpochSlots (d : Input p278Size) (n : Nat)
    (old : P278State) (b : P278Table) : Prop :=
  ∀ (l : Lot p278Size) (h : Nat),
    p278HasSlot (some b) l h →
    d.release l / 600 ≤ (h : ℝ) ∧
    b.alpha l ≤ h ∧ d.release l ≤ (b.alpha l : ℝ) * 600 ∧
    ((∃ a : P278Table, old = some a ∧
        p278HasSlot old l h ∧ a.alpha l = b.alpha l) ∨
      (d.release l ≤ (n : ℝ) * 600 ∧ b.alpha l = n ∧ n ≤ h))

-- 服务时长按事件逐项累加。空访问仍计准备时长，不设完工上界。
def p278FullService (d : Input p278Size) (prev : Site p278Size)
    (time : ℝ) (v : Visit p278Size) : Prop :=
  0 ≤ v.arrival ∧ 0 ≤ v.start ∧ 0 ≤ v.finish ∧
  time + d.travel prev v.site ≤ v.arrival ∧
  v.arrival ≤ v.start ∧
  v.finish - v.start = d.setup + (v.events.map (duration d)).sum ∧
  1 ≤ v.dock ∧ v.dock ≤ d.docks v.site

-- 表头表示栈顶。processEvents 逐事件核验工厂、释放、取货时段、
-- 压栈、栈顶弹出及容量上界。正货量保证栈载量非负。
-- 空事件表传递原栈，路线结束只要求栈空。
def p278FullVisits (d : Input p278Size) (t : Truck p278Size) :
    Site p278Size → ℝ → List (Lot p278Size) → List (Visit p278Size) → Prop
  | _, _, stack, [] => stack = []
  | prev, time, stack, v :: vs =>
    p278FullService d prev time v ∧
    ∃ out, processEvents d t v stack v.events out ∧
      p278FullVisits d t v.site v.finish out vs

theorem p278ForgetEarlyFinish (d : Input p278Size) (t : Truck p278Size)
    (prev : Site p278Size) (time : ℝ) (stack : List (Lot p278Size))
    (vs : List (Visit p278Size))
    (h : p278Visits d t prev time stack vs) :
    p278FullVisits d t prev time stack vs := by
  induction vs generalizing prev time stack with
  | nil =>
    simpa only [p278Visits, p278FullVisits] using h
  | cons v vs ih =>
    rw [p278Visits] at h
    rw [p278FullVisits]
    obtain ⟨hs, out, he, hr⟩ := h
    obtain ⟨ha, hb, hc, _, hd, hf, hg, hj, hk⟩ := hs
    exact ⟨⟨ha, hb, hc, hd, hf, hg, hj, hk⟩,
      out, he, ih v.site v.finish out hr⟩

-- 本参数只有一个批次。尚无事件时没有已承诺批次；
-- 一旦承诺该批次，有效表中须包含完整的同车取送。
def p278Active (d : Input p278Size) (b : P278Table) : Prop :=
  (∀ t, p278FullVisits d t (d.origin t) (d.available t) [] (b.routes t)) ∧
  docksFree b.routes ∧
  (p278HasEvent b → p278Once b.routes)

def p278Step (d : Input p278Size) (n : Nat)
    (old new : P278State) : Prop :=
  p278Preserve n old new ∧
  ∀ b, new = some b → p278Active d b ∧ p278EpochSlots d n old b

-- 交付确认使用交货访问的整段结束时刻。
def p278Delivered (s : P278State) (time : ℝ) : Prop :=
  ∀ l : Lot p278Size, ∃ t v,
    v ∈ p278StateRoutes s t ∧ Event.delivery l ∈ v.events ∧
    v.finish ≤ time

-- B n 是第 n 期动作之前的承诺状态。每期更新后检验有效表，
-- 到全部交货后的调度时刻冻结最终表，以后保持且不再发出动作。
def p278DynamicCommit (d : Input p278Size) (π : P278Policy p278Size)
    (b : P278Table) : Prop :=
  (∀ n H H', H = H' → π n H = π n H') ∧
  ∃ B : Nat → P278State,
    B 0 = none ∧
    (∀ n, B (n+1) = p278Update (B n) (π n (p278History d n (B n))) ∧
      p278Step d n (B n) (B (n+1))) ∧
    (∃ n, B n = some b ∧ p278Delivered (B n) ((n : ℝ) * 600)) ∧
    ∀ n, p278Delivered (B n) ((n : ℝ) * 600) →
      B n = some b ∧ π n (p278History d n (B n)) = none

def p278Final (d : Input p278Size) (x : P278Raw p278Size) : Prop :=
  p278DynamicCommit d x.policy x.booking ∧
  p278Active d x.booking ∧
  p278Once x.booking.routes ∧
  (∀ (t : Truck p278Size) (v : Visit p278Size) (l : Lot p278Size),
    v ∈ x.booking.routes t → Event.delivery l ∈ v.events →
    x.lotEnd l = v.finish) ∧
  (∀ l, 0 ≤ x.lotEnd l) ∧
  ∀ o, (∃ l, d.parent l = o ∧ x.lotEnd l = x.orderEnd o) ∧
    ∀ l, d.parent l = o → x.lotEnd l ≤ x.orderEnd o

def p278ExactCost (d : Input p278Size) (x : P278Raw p278Size) : ℝ :=
  d.penalty * (∑ o, max 0 ((x.orderEnd o - d.deadline o) / 3600)) +
    (∑ t, routeDistance d (d.origin t) (x.booking.routes t)) /
      ((p278Size.extraTrucks + 1 : Nat) : ℝ)

-- 主问题采用完整有限表动作，公开投影保留每一次访问。
def p278DynamicModel : P278Model where
  Raw := fun _ => P278Raw p278Size
  accepts := p278InputLaw
  feasible := p278Final
  observe := fun _ x => x.booking.routes
  value := p278ExactCost
  sense := indexedSheet.sense

theorem p278BookActive : p278Active p278Data p278Book := by
  refine ⟨?_, p278DockProof, fun _ => p278OnceProof⟩
  intro t
  exact p278ForgetEarlyFinish p278Data t _ _ _ _ (p278RouteProof t)

theorem p278InitialPreserve :
    p278Preserve 0 none (some p278Book) := by
  intro t i v
  constructor
  · intro h
    change ([] : List (Visit p278Size)).get? i = some v at h
    cases i <;> simp [List.get?] at h
  · intro h
    right
    change (p278Routes t).get? i = some v at h
    rcases p278Lookup h with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      norm_num [p278Pick, p278Drop, p278Empty]

theorem p278InitialSlots :
    p278EpochSlots p278Data 0 none p278Book := by
  intro l h hs
  obtain ⟨t, v, hv, he⟩ := hs
  obtain ⟨hr, ha, hd, hall⟩ := p278SlotProof l
  obtain ⟨hc, hh⟩ := hall t v h hv he
  refine ⟨hc, hh, hd, Or.inr ⟨?_, ha, Nat.zero_le h⟩⟩
  simpa only [Nat.cast_zero] using hr

theorem p278RetainedStep (n : Nat) :
    p278Step p278Data n (some p278Book) (some p278Book) := by
  constructor
  · intro t i v
    exact ⟨fun h _ => h, fun h => Or.inl h⟩
  · intro b hb
    have e : p278Book = b := Option.some.inj hb
    subst b
    refine ⟨p278BookActive, ?_⟩
    intro l h hs
    obtain ⟨hc, hh, hd, _⟩ := p278InitialSlots l h hs
    exact ⟨hc, hh, hd, Or.inl ⟨p278Book, rfl, hs, rfl⟩⟩

-- 第零期只读取唯一批次的已释放记录，提交完整表。
-- 第一期时已全部交付，之后的空动作保持原承诺。
theorem p278DynamicProof :
    p278DynamicCommit p278Data p278Rule p278Book := by
  have h0 : p278Rule 0 (p278History p278Data 0 none) = some p278Book := by
    norm_num [p278Rule, p278History, p278Data, Option.map]
  refine ⟨fun n _ _ e => congrArg (p278Rule n) e,
    p278Ledger, rfl, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      constructor
      · change some p278Book =
          p278Update none (p278Rule 0 (p278History p278Data 0 none))
        rw [h0]
        rfl
      · refine ⟨p278InitialPreserve, ?_⟩
        intro b hb
        change some p278Book = some b at hb
        have e := Option.some.inj hb
        subst b
        exact ⟨p278BookActive, p278InitialSlots⟩
    | succ n =>
      exact ⟨rfl, p278RetainedStep (n+1)⟩
  · refine ⟨1, rfl, ?_⟩
    intro l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    refine ⟨0, p278Drop, ?_, ?_, ?_⟩
    · change p278Drop ∈ [p278Pick, p278Drop]
      simp
    · change (Event.delivery (0 : Lot p278Size) : Event p278Size) ∈
        p278Drop.events
      simp [p278Drop]
    · norm_num [p278Drop]
  · intro n hn
    cases n with
    | zero =>
      obtain ⟨t, v, hv, _, _⟩ := hn 0
      change v ∈ ([] : List (Visit p278Size)) at hv
      simp at hv
    | succ n => exact ⟨rfl, rfl⟩

-- 车零依次取送，栈载量为零、一、零。车一行驶五秒后空访一秒。
-- 厂零同口的两个服务区间为一至三秒、五至六秒。
theorem p278DynamicFeasible : p278Final p278Data p278Witness := by
  refine ⟨p278DynamicProof, p278BookActive, p278OnceProof,
    p278CompletionProof, ?_, ?_⟩
  · intro l
    change (0 : ℝ) ≤ 15
    norm_num
  · intro o
    exact ⟨⟨0, Subsingleton.elim _ _, rfl⟩, fun _ _ => le_rfl⟩

-- 母单十五秒完成，期限十四秒，迟到费用为一。
-- 两车有向里程分别为二和四，平均为三。
theorem p278DynamicValue : p278ExactCost p278Data p278Witness = 4 := by
  change (3600 : ℝ) *
      (∑ _o : Fin 1, max 0 (((15 : ℝ) - 14) / 3600)) +
      (∑ t : Fin 2, routeDistance p278Data t (p278Routes t)) /
        ((2 : Nat) : ℝ) = 4
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change (3600 : ℝ) * max 0 ((15 - 14) / 3600) +
    ((0 + (2 + 0)) + (4 + 0)) / ((2 : Nat) : ℝ) = 4
  norm_num [max_def]

theorem p278DynamicReachable :
    PlanGraph.Reachable p278DynamicModel p278Data p278Routes 4 := by
  exact ⟨p278Witness, p278DynamicFeasible, rfl, p278DynamicValue⟩

theorem p278DynamicSeparation :
    ¬ PlanGraph.Equivalent (WholeReference.model p278Size)
      p278DynamicModel := by
  intro heq
  have hr := (heq.2 p278Data p278ReferenceInput p278Routes 4).mpr
    p278DynamicReachable
  exact p278ReferenceExcludes 4 hr

-- 辅助口径单独分析。若访问均由批次事件生成，每次访问必有事件。
-- 此性质不加入上面的主问题。下面另造参考可行的首访为空的方案。
def p278LotGenerated (r : Plan p278Size) : Prop :=
  ∀ t v, v ∈ r t → ∃ e, e ∈ v.events

def p278FirstEmpty : Visit p278Size :=
  ⟨0, 1, 0, 0, 1, []⟩

def p278SecondRoutes : Plan p278Size :=
  fun t => if t = 0 then [p278FirstEmpty, p278Pick, p278Drop] else []

def p278SecondDecision : Decision p278Size :=
  ⟨p278SecondRoutes, fun _ => 15⟩

-- 首访在起厂从零至一秒，准备结束恰与取货开始相接。
-- 车一不出动。车零末访以交货结束，满足参考的附加检查。
theorem p278SecondVisits (t : Truck p278Size) :
    processVisits p278Data t (p278Data.origin t) (p278Data.available t)
      [] (p278SecondRoutes t) := by
  rcases p278Trucks t with rfl | rfl
  · change processVisits p278Data 0 0 0 []
      [p278FirstEmpty, p278Pick, p278Drop]
    rw [processVisits]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, [], ?_, ?_⟩
    · norm_num [p278Data, p278FirstEmpty]
    · norm_num [p278FirstEmpty]
    · norm_num [p278Data, p278FirstEmpty]
    · norm_num [p278FirstEmpty]
    · norm_num [p278Data, p278FirstEmpty]
    · intro h
      cases h
    · simp [p278FirstEmpty, processEvents]
    · rw [processVisits]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, [0], ?_, ?_⟩
      · norm_num [p278Data, p278FirstEmpty, p278Pick]
      · norm_num [p278Pick]
      · norm_num [p278Data, p278Pick, duration]
      · norm_num [p278Pick]
      · norm_num [p278Data, p278Pick]
      · intro h
        cases h
      · norm_num [p278Data, p278Pick, processEvents]
      · rw [processVisits]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, [], ?_, ?_⟩
        · norm_num [p278Data, p278Pick, p278Drop, p278SitesNe]
        · norm_num [p278Drop]
        · norm_num [p278Data, p278Drop, duration]
        · norm_num [p278Drop]
        · norm_num [p278Data, p278Drop]
        · intro _
          exact ⟨0, [], rfl⟩
        · change processEvents p278Data 0 p278Drop [0]
            [.delivery 0] []
          rw [processEvents]
          refine ⟨[], rfl, rfl, ?_, ?_⟩
          · norm_num [p278Data]
          · simp [processEvents]
        · simp [processVisits]
  · change processVisits p278Data 1 1 0 [] []
    simp [processVisits]

theorem p278SecondLookup {t : Truck p278Size} {i : Nat}
    {v : Visit p278Size}
    (h : (p278SecondRoutes t).get? i = some v) :
    t = 0 ∧
    ((i = 0 ∧ v = p278FirstEmpty) ∨
     (i = 1 ∧ v = p278Pick) ∨
     (i = 2 ∧ v = p278Drop)) := by
  rcases p278Trucks t with rfl | rfl
  · refine ⟨rfl, ?_⟩
    change [p278FirstEmpty, p278Pick, p278Drop].get? i = some v at h
    cases i with
    | zero =>
      change some p278FirstEmpty = some v at h
      exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
    | succ i =>
      cases i with
      | zero =>
        change some p278Pick = some v at h
        exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
      | succ i =>
        cases i with
        | zero =>
          change some p278Drop = some v at h
          exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)
        | succ i => simp [List.get?] at h
  · change ([] : List (Visit p278Size)).get? i = some v at h
    cases i <;> simp [List.get?] at h

theorem p278SecondDocks : docksFree p278SecondRoutes := by
  intro t u i j v w diff hv hw _ _
  obtain ⟨rfl, hi⟩ := p278SecondLookup hv
  obtain ⟨rfl, hj⟩ := p278SecondLookup hw
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [p278FirstEmpty, p278Pick, p278Drop] at diff ⊢

theorem p278SecondFinish (o : Order p278Size) (z : ℝ)
    (hz : finishAt p278Data p278SecondRoutes o z) :
    z = 15 := by
  obtain ⟨t, v, l, hv, he, _, hz⟩ := hz
  rcases p278Trucks t with rfl | rfl
  · change v ∈ [p278FirstEmpty, p278Pick, p278Drop] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · simp [p278FirstEmpty] at he
    · simp [p278Pick] at he
    · exact hz.symm
  · change v ∈ ([] : List (Visit p278Size)) at hv
    simp at hv

theorem p278SecondFeasible :
    (WholeReference.model p278Size).feasible p278Data
      p278SecondDecision := by
  refine ⟨p278SecondVisits, ?_, p278SecondDocks, ?_⟩
  · intro l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    constructor
    · change (∑ t : Fin 2, visitCount (p278SecondRoutes t) 0 true) = 1
      rw [Fin.sum_univ_two]
      rfl
    · change (∑ t : Fin 2, visitCount (p278SecondRoutes t) 0 false) = 1
      rw [Fin.sum_univ_two]
      rfl
  · intro o
    change finishAt p278Data p278SecondRoutes o 15 ∧
      ∀ z, finishAt p278Data p278SecondRoutes o z → z ≤ 15
    constructor
    · refine ⟨0, p278Drop, 0, ?_, ?_, Subsingleton.elim _ _, rfl⟩
      · change p278Drop ∈ [p278FirstEmpty, p278Pick, p278Drop]
        simp
      · simp [p278Drop]
    · intro z hz
      exact le_of_eq (p278SecondFinish o z hz)

-- 首访与取货都在起厂，车零只有到交货厂的二单位里程。
-- 不出动车辆计零，平均里程为一，迟到费用仍为一。
theorem p278SecondValue :
    (WholeReference.model p278Size).value p278Data
      p278SecondDecision = (2 : ℝ) := by
  change (3600 : ℝ) *
      (∑ _o : Fin 1, max 0 (((15 : ℝ) - 14) / 3600)) +
      (∑ t : Fin 2, routeDistance p278Data t (p278SecondRoutes t)) /
        ((2 : Nat) : ℝ) = 2
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change (3600 : ℝ) * max 0 ((15 - 14) / 3600) +
    ((0 + (0 + (2 + 0))) + 0) / ((2 : Nat) : ℝ) = 2
  norm_num [max_def]

theorem p278SecondReachable :
    PlanGraph.Reachable (WholeReference.model p278Size)
      p278Data p278SecondRoutes 2 := by
  exact ⟨p278SecondDecision, p278SecondFeasible, rfl, p278SecondValue⟩

theorem p278SecondNotGenerated :
    ¬ p278LotGenerated p278SecondRoutes := by
  intro hg
  have hv : p278FirstEmpty ∈ p278SecondRoutes 0 := by
    change p278FirstEmpty ∈ [p278FirstEmpty, p278Pick, p278Drop]
    simp
  obtain ⟨e, he⟩ := hg 0 p278FirstEmpty hv
  change e ∈ ([] : List (Event p278Size)) at he
  simp at he

-- 这一辅助结论覆盖任意仅由批次事件生成访问的实现。
-- 不限定其策略更新、终止规则、私有变量或目标计算方式。
theorem p278GeneratedSeparation (m : P278Model)
    (hg : ∀ x : m.Raw p278Data, m.feasible p278Data x →
      p278LotGenerated (m.observe p278Data x)) :
    ¬ PlanGraph.Equivalent (WholeReference.model p278Size) m := by
  intro heq
  obtain ⟨x, hx, ho, _⟩ :=
    (heq.2 p278Data p278ReferenceInput p278SecondRoutes 2).mp
      p278SecondReachable
  have hp := hg x hx
  rw [ho] at hp
  exact p278SecondNotGenerated hp

-- 在仅由批次事件生成访问的动作编码中，每次访问携带首事件和余表。
-- 由编码本身推出投影非空，无须把非空条件加到原稿主问题。
structure P278EventVisit where
  site : Site p278Size
  dock : Nat
  arrival : ℝ
  start : ℝ
  finish : ℝ
  firstEvent : Event p278Size
  remaining : List (Event p278Size)

def p278DecodeVisit (v : P278EventVisit) : Visit p278Size :=
  ⟨v.site, v.dock, v.arrival, v.start, v.finish,
    v.firstEvent :: v.remaining⟩

structure P278EventTable where
  routes : Truck p278Size → List P278EventVisit
  alpha : Lot p278Size → Nat

def p278DecodeTable (b : P278EventTable) : P278Table :=
  ⟨fun t => (b.routes t).map p278DecodeVisit, b.alpha⟩

structure P278EventRaw where
  policy : Nat → P278History p278Size → Option P278EventTable
  booking : P278EventTable
  lotEnd : Lot p278Size → ℝ
  orderEnd : Order p278Size → ℝ

def p278DecodeRaw (x : P278EventRaw) : P278Raw p278Size :=
  ⟨fun n H => (x.policy n H).map p278DecodeTable,
    p278DecodeTable x.booking, x.lotEnd, x.orderEnd⟩

def p278EventModel : P278Model where
  Raw := fun _ => P278EventRaw
  accepts := p278InputLaw
  feasible := fun d x => p278Final d (p278DecodeRaw x)
  observe := fun _ x => (p278DecodeTable x.booking).routes
  value := fun d x => p278ExactCost d (p278DecodeRaw x)
  sense := indexedSheet.sense

theorem p278DecodedGenerated (b : P278EventTable) :
    p278LotGenerated (p278DecodeTable b).routes := by
  intro t v hv
  change v ∈ (b.routes t).map p278DecodeVisit at hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact ⟨w.firstEvent, List.mem_cons_self _ _⟩

theorem p278EventSeparation :
    ¬ PlanGraph.Equivalent (WholeReference.model p278Size)
      p278EventModel := by
  apply p278GeneratedSeparation
  intro x _
  exact p278DecodedGenerated (x : P278EventRaw).booking

-- 两种口径分别给出整模证书。完整表口径采用原稿允许的有限事件表，
-- 批次生成口径采用带首事件的动作编码，二者各自独立核验。
inductive P278ActionSpace
  | fullTable
  | eventTable

def p278Candidate : P278ActionSpace → P278Model
  | .fullTable => p278DynamicModel
  | .eventTable => p278EventModel

theorem strictResult : ∀ a : P278ActionSpace,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p278Size)
      (p278Candidate a) := by
  intro a
  apply PlanGraph.Strict.refuted_iff.mpr
  cases a with
  | fullTable => exact p278DynamicSeparation
  | eventTable => exact p278EventSeparation

end
#print axioms strictResult
