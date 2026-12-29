import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

-- TYPE: graph
-- IDS: data_consistency, data_domains, decision_domains, policy_law, history_law,
-- causality, release_slot, event_once, event_factory, service_duration, route_timing,
-- pickup_timing, dock_range, dock_nonoverlap, stack_law, stack_load, completion,
-- parent_completion, late_law, mileage_law, boundaries, admissible_law, objective
-- CLAIM: 两厂、两车、一单一批，第一辆车在 1 至 3 秒取货、13 至 15 秒交货，
-- 第二辆车在 5 至 6 秒作一次没有事件的访问。原稿允许该方案，目标为 4。
-- 参考模型对该公开方案的所有目标值均不可达。任何容纳下述原稿策略子类
-- 的实现，即使不要求其保持目标值，也不可能与参考模型图等价。
-- LINK: 原稿允许有限事件序列为空，服务仍计准备时间，没有末次访问必须
-- 以交货事件结束的条件。参考 processVisits 额外要求这一条件。
-- 只使用第零时段一次承诺、以后不调整、全部服务在下一时段之前结束的策略。
-- 该子类无须决定同时执行与调整的先后顺序，不声称穷尽原稿的动态策略。
-- 见证满足原稿及参考输入域，空访问发生在全部交货完成之前。

open WholeReference
open scoped BigOperators

noncomputable section

abbrev p278Size : Parameter := ⟨2, 1, 1, 1⟩

def p278Data : Input p278Size where
  parent := fun _ => 0
  pickup := fun _ => 0
  dropoff := fun _ => 1
  qty := fun _ => 1
  parentQty := fun _ => 1
  release := fun _ => 0
  deadline := fun _ => 14
  loadTime := fun _ => 1
  unloadTime := fun _ => 1
  origin := fun t => t
  available := fun _ => 0
  capacity := fun _ => 15
  docks := fun _ => 1
  travel := fun i j => if i = j then 0 else if i = 0 then 10 else 5
  distance := fun i j => if i = j then 0 else if i = 0 then 2 else 4
  setup := 1
  penalty := 3600

def p278Pick : Visit p278Size :=
  ⟨0, 1, 1, 1, 3, [.pickup 0 0]⟩

def p278Drop : Visit p278Size :=
  ⟨1, 1, 13, 13, 15, [.delivery 0]⟩

def p278Empty : Visit p278Size :=
  ⟨0, 1, 5, 5, 6, []⟩

def p278Routes : Plan p278Size :=
  fun t => if t = 0 then [p278Pick, p278Drop] else [p278Empty]

-- 在参考接受域内补齐原稿其余数据符号限制。
def p278Domain {p : Parameter} (d : Input p) : Prop :=
  (model p).accepts d ∧
  (∀ o, 0 < d.parentQty o ∧ 0 ≤ d.deadline o) ∧
  (∀ t, 0 ≤ d.available t) ∧
  (∀ i, 0 < d.docks i) ∧
  0 ≤ d.penalty

theorem p278ReferenceInput : (model p278Size).accepts p278Data := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    norm_num [p278Data]
  · intro o
    have ho : o = 0 := Subsingleton.elim _ _
    subst o
    refine ⟨⟨0, rfl⟩, ?_⟩
    change (∑ _l : Fin 1, if (0 : Fin 1) = 0 then (1 : ℝ) else 0) = 1
    simp [Fin.sum_univ_one]
  · norm_num [p278Data]
  · intro i j
    by_cases e : i = j
    · subst j
      norm_num [p278Data]
    · simp only [p278Data, if_neg e]
      by_cases z : i = 0 <;> norm_num [z]
  · intro t
    norm_num [p278Data]

theorem p278OriginalInput : p278Domain p278Data := by
  refine ⟨p278ReferenceInput, ?_, ?_, ?_, ?_⟩
  · intro o
    norm_num [p278Data]
  · intro t
    norm_num [p278Data]
  · intro i
    norm_num [p278Data]
  · norm_num [p278Data]

-- 时段编号 h 保存在公开的 pickup 事件中，承诺时段 alpha 单独保存。
structure P278Booking (p : Parameter) where
  routes : Plan p
  alpha : Lot p → Nat

structure P278History (p : Parameter) where
  time : ℝ
  released :
    Lot p → Option (Order p × Site p × Site p × ℝ × ℝ × ℝ × ℝ × ℝ)
  fleet : Truck p → Site p × ℝ × ℝ
  docks : Site p → Nat
  travel : Site p → Site p → ℝ
  distance : Site p → Site p → ℝ
  setup : ℝ
  penalty : ℝ
  previous : Option (P278Booking p)

def p278History {p : Parameter} (d : Input p) (n : Nat)
    (old : Option (P278Booking p)) : P278History p where
  time := (n : ℝ) * 600
  released := fun l =>
    if d.release l ≤ (n : ℝ) * 600 then
      some (d.parent l, d.pickup l, d.dropoff l, d.qty l, d.release l,
        d.loadTime l, d.unloadTime l, d.deadline (d.parent l))
    else none
  fleet := fun t => (d.origin t, d.available t, d.capacity t)
  docks := d.docks
  travel := d.travel
  distance := d.distance
  setup := d.setup
  penalty := d.penalty
  previous := old

abbrev P278Policy (p : Parameter) :=
  Nat → P278History p → Option (P278Booking p)

-- 本子类的唯一非空动作是从空状态提交一份完整承诺。
-- 无动作时原承诺完整保留，因而从未修改已执行部分。
def p278Update {p : Parameter} (old : Option (P278Booking p)) :
    Option (P278Booking p) → Option (P278Booking p)
  | none => old
  | some b => some b

def p278Commit {p : Parameter} (d : Input p) (π : P278Policy p)
    (b : P278Booking p) : Prop :=
  (∀ n H H', H = H' → π n H = π n H') ∧
  ∃ B : Nat → Option (P278Booking p),
    B 0 = none ∧
    π 0 (p278History d 0 (B 0)) = some b ∧
    (∀ n, π (n+1) (p278History d (n+1) (B (n+1))) = none) ∧
    ∀ n,
      B (n+1) = p278Update (B n) (π n (p278History d n (B n))) ∧
      B (n+1) = some b

-- 对整数 h，r / 600 ≤ h 正是上取整下界的实数形式。
-- processEvents 另行核验 r ≤ 600h ≤ S，故也有 r ≤ S。
def p278Slots {p : Parameter} (d : Input p) (b : P278Booking p) : Prop :=
  ∀ l, d.release l ≤ (0 : ℝ) * 600 ∧
    b.alpha l = 0 ∧ d.release l ≤ (b.alpha l : ℝ) * 600 ∧
    ∀ (t : Truck p) (v : Visit p) (h : Nat),
      v ∈ b.routes t → Event.pickup l h ∈ v.events →
      d.release l / 600 ≤ (h : ℝ) ∧ b.alpha l ≤ h

def p278Service {p : Parameter} (d : Input p) (prev : Site p)
    (time : ℝ) (v : Visit p) : Prop :=
  0 ≤ v.arrival ∧ 0 ≤ v.start ∧ 0 ≤ v.finish ∧ v.finish < 600 ∧
  time + d.travel prev v.site ≤ v.arrival ∧ v.arrival ≤ v.start ∧
  v.finish - v.start = d.setup + (v.events.map (duration d)).sum ∧
  1 ≤ v.dock ∧ v.dock ≤ d.docks v.site

-- 复用事件递推，以表头表示栈顶。货量严格为正保证任意栈载量非负。
-- 空事件表保持栈不变。每条路线的最终要求只有空栈。
def p278Visits {p : Parameter} (d : Input p) (t : Truck p) :
    Site p → ℝ → List (Lot p) → List (Visit p) → Prop
  | _, _, stack, [] => stack = []
  | prev, time, stack, v :: vs =>
    p278Service d prev time v ∧
    ∃ out, processEvents d t v stack v.events out ∧
      p278Visits d t v.site v.finish out vs

def p278Once {p : Parameter} (x : Plan p) : Prop :=
  ∀ l, (∑ t, visitCount (x t) l true) = 1 ∧
    (∑ t, visitCount (x t) l false) = 1 ∧
    ∃ t, visitCount (x t) l true = 1 ∧ visitCount (x t) l false = 1

structure P278Raw (p : Parameter) where
  policy : P278Policy p
  booking : P278Booking p
  lotEnd : Lot p → ℝ
  orderEnd : Order p → ℝ

def p278Legal {p : Parameter} (d : Input p) (x : P278Raw p) : Prop :=
  p278Domain d ∧
  p278Commit d x.policy x.booking ∧
  p278Slots d x.booking ∧
  (∀ t, p278Visits d t (d.origin t) (d.available t) [] (x.booking.routes t)) ∧
  p278Once x.booking.routes ∧
  docksFree x.booking.routes ∧
  (∀ (t : Truck p) (v : Visit p) (l : Lot p),
    v ∈ x.booking.routes t → Event.delivery l ∈ v.events →
    x.lotEnd l = v.finish) ∧
  (∀ l, 0 ≤ x.lotEnd l) ∧
  ∀ o, (∃ l, d.parent l = o ∧ x.lotEnd l = x.orderEnd o) ∧
    ∀ l, d.parent l = o → x.lotEnd l ≤ x.orderEnd o

-- 母订单完成时刻已由上面的取到最大值及上界两项确定。
-- 直接复用参考的迟到、零访问里程、有向里程及全车队平均值公式。
def p278Slice (p : Parameter) :
    ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => P278Raw p
  accepts := p278Domain
  feasible := p278Legal
  observe := fun _ x => x.booking.routes
  value := fun d x =>
    (model p).value d (⟨x.booking.routes, x.orderEnd⟩ : Decision p)
  sense := .min

def p278Book : P278Booking p278Size :=
  ⟨p278Routes, fun _ => 0⟩

-- 仅查看当前历史中唯一批次是否已释放，以后各时段均无动作。
def p278Rule : P278Policy p278Size
  | 0, H => (H.released 0).map (fun _ => p278Book)
  | _ + 1, _ => none

def p278Ledger : Nat → Option (P278Booking p278Size)
  | 0 => none
  | _ + 1 => some p278Book

def p278Witness : P278Raw p278Size :=
  ⟨p278Rule, p278Book, fun _ => 15, fun _ => 15⟩

theorem p278PolicyProof : p278Commit p278Data p278Rule p278Book := by
  have h0 : p278Rule 0 (p278History p278Data 0 none) = some p278Book := by
    norm_num [p278Rule, p278History, p278Data, Option.map]
  refine ⟨fun n _ _ e => congrArg (p278Rule n) e,
    p278Ledger, rfl, h0, fun _ => rfl, ?_⟩
  intro n
  cases n with
  | zero =>
    change some p278Book =
      p278Update none (p278Rule 0 (p278History p278Data 0 none)) ∧
      some p278Book = some p278Book
    rw [h0]
    exact ⟨rfl, rfl⟩
  | succ n => exact ⟨rfl, rfl⟩

theorem p278SlotProof : p278Slots p278Data p278Book := by
  intro l
  refine ⟨by norm_num [p278Data], rfl,
    by norm_num [p278Data, p278Book], ?_⟩
  intro t v h _ _
  change (0 : ℝ) / 600 ≤ (h : ℝ) ∧ 0 ≤ h
  rw [zero_div]
  exact ⟨Nat.cast_nonneg h, Nat.zero_le h⟩

theorem p278Trucks : ∀ t : Truck p278Size, t = 0 ∨ t = 1 := by
  decide

theorem p278SitesNe : (0 : Site p278Size) ≠ 1 := by
  decide

theorem p278RouteProof (t : Truck p278Size) :
    p278Visits p278Data t (p278Data.origin t) (p278Data.available t)
      [] (p278Routes t) := by
  rcases p278Trucks t with rfl | rfl
  · change p278Visits p278Data 0 0 0 [] [p278Pick, p278Drop]
    rw [p278Visits]
    refine ⟨?_, [0], ?_, ?_⟩
    · norm_num [p278Service, p278Pick, p278Data, duration]
    · norm_num [p278Pick, p278Data, processEvents]
    · rw [p278Visits]
      refine ⟨?_, [], ?_, ?_⟩
      · norm_num [p278Service, p278Pick, p278Drop, p278Data, duration,
          p278SitesNe]
      · change processEvents p278Data 0 p278Drop [0] [.delivery 0] []
        rw [processEvents]
        refine ⟨[], rfl, rfl, ?_, ?_⟩
        · norm_num [p278Data]
        · simp [processEvents]
      · simp [p278Visits]
  · change p278Visits p278Data 1 1 0 [] [p278Empty]
    rw [p278Visits]
    refine ⟨?_, [], ?_, ?_⟩
    · norm_num [p278Service, p278Empty, p278Data, Ne.symm p278SitesNe]
    · simp [processEvents, p278Empty]
    · simp [p278Visits]

theorem p278OnceProof : p278Once p278Routes := by
  intro l
  have hl : l = 0 := Subsingleton.elim _ _
  subst l
  refine ⟨?_, ?_, 0, rfl, rfl⟩
  · change (∑ t : Fin 2, visitCount (p278Routes t) 0 true) = 1
    conv_lhs => rw [Fin.sum_univ_two]
    rfl
  · change (∑ t : Fin 2, visitCount (p278Routes t) 0 false) = 1
    conv_lhs => rw [Fin.sum_univ_two]
    rfl

theorem p278Lookup {t : Truck p278Size} {i : Nat} {v : Visit p278Size}
    (h : (p278Routes t).get? i = some v) :
    (t = 0 ∧ i = 0 ∧ v = p278Pick) ∨
    (t = 0 ∧ i = 1 ∧ v = p278Drop) ∨
    (t = 1 ∧ i = 0 ∧ v = p278Empty) := by
  rcases p278Trucks t with rfl | rfl
  · change [p278Pick, p278Drop].get? i = some v at h
    cases i with
    | zero =>
      change some p278Pick = some v at h
      exact Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
    | succ i =>
      cases i with
      | zero =>
        change some p278Drop = some v at h
        exact Or.inr (Or.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
      | succ i =>
        simp [List.get?] at h
  · change [p278Empty].get? i = some v at h
    cases i with
    | zero =>
      change some p278Empty = some v at h
      exact Or.inr (Or.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩)
    | succ i =>
      simp [List.get?] at h

theorem p278DockProof : docksFree p278Routes := by
  intro t u i j v w diff hv hw _ _
  rcases p278Lookup hv with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases p278Lookup hw with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num [p278Pick, p278Drop, p278Empty] at diff ⊢

theorem p278CompletionProof (t : Truck p278Size) (v : Visit p278Size)
    (l : Lot p278Size) (hv : v ∈ p278Routes t)
    (he : Event.delivery l ∈ v.events) : (15 : ℝ) = v.finish := by
  rcases p278Trucks t with rfl | rfl
  · change v ∈ [p278Pick, p278Drop] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · simp [p278Pick] at he
    · rfl
  · change v ∈ [p278Empty] at hv
    simp only [List.mem_singleton] at hv
    subst v
    simp [p278Empty] at he

theorem p278Feasible : p278Legal p278Data p278Witness := by
  refine ⟨p278OriginalInput, p278PolicyProof, p278SlotProof,
    p278RouteProof, p278OnceProof, p278DockProof,
    p278CompletionProof, ?_, ?_⟩
  · intro l
    change (0 : ℝ) ≤ 15
    norm_num
  · intro o
    exact ⟨⟨0, Subsingleton.elim _ _, rfl⟩, fun _ _ => le_rfl⟩

-- 迟到一秒，费用为 3600 × (1 / 3600) = 1。
-- 两辆车各行驶 2 和 4，平均里程为 3。
theorem p278ValueProof :
    (p278Slice p278Size).value p278Data p278Witness = (4 : ℝ) := by
  change (3600 : ℝ) *
      (∑ _o : Fin 1, max 0 (((15 : ℝ) - 14) / 3600)) +
      (∑ t : Fin 2, routeDistance p278Data t (p278Routes t)) /
        ((2 : Nat) : ℝ) = 4
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  change (3600 : ℝ) * max 0 ((15 - 14) / 3600) +
    ((0 + (2 + 0)) + (4 + 0)) / ((2 : Nat) : ℝ) = 4
  norm_num [max_def]

theorem p278OriginalReachable :
    PlanGraph.Reachable (p278Slice p278Size) p278Data p278Routes 4 := by
  exact ⟨p278Witness, p278Feasible, rfl, p278ValueProof⟩

-- 投影固定后，任意参考私有提升在第二辆车上都必须处理同一个单元素列表。
-- 末次访问的事件表为空，不可能分解成某个前缀再接一个交货事件。
theorem p278ReferenceExcludes (z : Value p278Size) :
    ¬ PlanGraph.Reachable (model p278Size) p278Data p278Routes z := by
  rintro ⟨x, hf, hx, _⟩
  change (x : Decision p278Size).routes = p278Routes at hx
  have hr : processVisits p278Data 1 1 0 []
      ((x : Decision p278Size).routes 1) := hf.1 1
  rw [hx] at hr
  change processVisits p278Data 1 1 0 [] [p278Empty] at hr
  rw [processVisits] at hr
  obtain ⟨_, _, _, _, _, last, _⟩ := hr
  obtain ⟨l, earlier, he⟩ := last rfl
  change ([] : List (Event p278Size)) = earlier ++ [.delivery l] at he
  have hlen := congrArg List.length he
  simp at hlen

-- 最后一项只要求任意忠实实现容纳该类合法的一次承诺方案。
-- 不对其私有决策类型、其他策略、接受谓词或目标值作额外假设。
theorem verified :
    (model p278Size).accepts p278Data ∧
    (p278Slice p278Size).accepts p278Data ∧
    PlanGraph.Reachable (p278Slice p278Size) p278Data p278Routes 4 ∧
    (∀ z, ¬ PlanGraph.Reachable (model p278Size) p278Data p278Routes z) ∧
    ¬ PlanGraph.Equivalent (model p278Size) (p278Slice p278Size) ∧
    ∀ m : ModelJudge.Model (Input p278Size) (Plan p278Size) (Value p278Size),
      (∀ x : P278Raw p278Size, p278Legal p278Data x →
        ∃ y : m.Raw p278Data, m.feasible p278Data y ∧
          m.observe p278Data y = x.booking.routes) →
      ¬ PlanGraph.Equivalent (model p278Size) m := by
  refine ⟨p278ReferenceInput, p278OriginalInput, p278OriginalReachable,
    p278ReferenceExcludes, ?_, ?_⟩
  · intro heq
    exact p278ReferenceExcludes 4
      ((heq.2 p278Data p278ReferenceInput p278Routes 4).mpr p278OriginalReachable)
  · intro m contains heq
    obtain ⟨y, hy, hp⟩ := contains p278Witness p278Feasible
    have hm : PlanGraph.Reachable m p278Data p278Routes (m.value p278Data y) :=
      ⟨y, hy, hp, rfl⟩
    exact p278ReferenceExcludes (m.value p278Data y)
      ((heq.2 p278Data p278ReferenceInput p278Routes (m.value p278Data y)).mpr hm)

end
#check _root_.verified
#print axioms verified
