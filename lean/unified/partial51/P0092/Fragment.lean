import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- TYPE: necessary
-- IDS: f_route_choice, f_eta_link, f_tau_recursion, f_s_def, f_avail, f_Vavail, f_fifo
-- CLAIM: 给出参考模型接受的双向各两班实例，证明指定公开计划及目标值零可达。
-- 该计划上行初始车0于400秒完成末站访问，原稿终到为375秒。
-- 下行正常班在570秒始发，指定车3初始可用时刻为400秒。
-- 原稿中车0必在该班的可用集合内，且严格早于车3可用，故该计划没有原稿提升。
-- LINK: 固定阻断为零基站9与10之间，控制站分别为9和10，采用参考模型给出的
-- 初始返回和正常全线路线，运行时间均为5秒，整备为零，初始返回各一班。
-- 库存允许任意取值。原稿的隐藏时刻、可用时刻和车辆集合均作存在量化。
-- 使用原稿末站出发减25秒的终到定义及历史终到站进入可用集合的原式。
-- 该实例满足公开输入要求。结论适用于实行所列原稿必要片段的所有模型，
-- 不要求补全其余客流定义，也不从单个辅助变量提升的差异推断图不等价。

open WholeReference
open scoped BigOperators Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

noncomputable section

def adjRefs (a : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => a :: adjRefs (a + 100) n

theorem adjRefsFacts (n : ℕ) (a : ℝ) :
    (adjRefs a n).length = n ∧
    (adjRefs a n).Pairwise (· < ·) ∧
    ∀ x ∈ adjRefs a n, a ≤ x := by
  induction n generalizing a with
  | zero => simp [adjRefs]
  | succ n ih =>
    obtain ⟨hl, hp, hb⟩ := ih (a + 100)
    rw [adjRefs, List.length_cons, hl, List.pairwise_cons]
    refine ⟨rfl, ⟨?_, hp⟩, ?_⟩
    · intro x hx
      have h := hb x hx
      linarith
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact le_of_eq h.symm
      · have h' := hb x h
        linarith

def adjInitialCar (r : Bool) : Car := if r then 0 else 1

def adjLocation (c : Car) : ℕ :=
  if c = 0 then 10 else if c = 1 then 9 else if c = 3 then 15 else 0

def adjAvailable (c : Car) : ℝ := if c = 3 then 400 else 0

def adjData : Input () where
  interruption := 0
  duration := 100
  earliest := fun _ => [0]
  disruptedCar := fun r _ => adjInitialCar r
  initialLocation := adjLocation
  available := adjAvailable
  running := fun _ _ => 5
  preparation := fun _ => 0
  referenceEta := fun r => adjRefs 750 (if r then 180 else 171)
  minutes := 360
  normalOD := fun _ _ _ _ => 0
  capacity := 1
  energy := fun _ => 0
  distance := fun _ => 0
  trainMass := 1
  passengerMass := 1
  energyPrice := 0
  distanceCost := 0
  timeCost := 0
  waitingCost := 0
  shortCost := 0

def adjTable : Table := fun r =>
  [⟨.initial, 250, 350, adjInitialCar r⟩,
   ⟨.regular, 750, 500, if r then 2 else 3⟩]

def adjPlan : Plan () := ⟨adjTable⟩

def adjRank (t : Train) : ℕ :=
  2 * t.2 + if t.1 then 0 else 1

def adjZero : Trace := ⟨fun _ _ => 0, fun _ _ => 0⟩

def adjRun : Run () := ⟨adjPlan, adjRank, adjZero, adjZero⟩

theorem adjAccepted : (WholeReference.model ()).accepts adjData := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < 100
    norm_num
  · change (0 : ℝ) < 1
    norm_num
  · exact (adjRefsFacts 171 750).1
  · exact (adjRefsFacts 180 750).1
  · intro r
    exact ⟨(adjRefsFacts (if r then 180 else 171) 750).2.1, le_rfl⟩
  · intro i
    change (0 : ℝ) < 5 ∧ (0 : ℝ) < 5 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0
    norm_num
  · intro c
    change adjLocation c < 16
    unfold adjLocation
    split_ifs <;> decide
  · intro r j _
    cases r <;> rfl
  · intro r j r' j' hj hj' hc
    change j < 1 at hj
    change j' < 1 at hj'
    refine ⟨?_, by omega⟩
    change adjInitialCar r = adjInitialCar r' at hc
    cases r <;> cases r' <;> simp [adjInitialCar] at hc ⊢
  · intro n r o v _
    rfl
  · intro n r o v
    exact le_rfl

-- 以下局部名称只用于展开参考文件的私有定义。
-- 后面的定义等价桥用 Iff.rfl 和 rfl 核对实际模型。

def adjTrains (s : Table) : Finset Train :=
  Finset.univ.biUnion fun r : Bool =>
    (Finset.range (s r).length).image (fun k => (r, k))

def adjJob (s : Table) (t : Train) : Service :=
  (s t.1).getD t.2 default

def adjPath (s : Table) (t : Train) : List ℕ :=
  let down := (List.range 10).reverse
  let up := (List.range 6).map (fun j => j + 10)
  match (adjJob s t).phase with
  | .initial => if t.1 then up else down
  | .loop => if t.1 then up.reverse ++ up else down.reverse ++ down
  | .regular => if t.1 then List.range 16 else (List.range 16).reverse

def adjControl (s : Table) (t : Train) : ℕ :=
  match (adjJob s t).phase with
  | .initial => 0
  | .loop => if t.1 then 6 else 10
  | .regular => if t.1 then 10 else 6

def adjEvents (s : Table) : Finset Event :=
  (adjTrains s).biUnion fun t =>
    (Finset.range (adjPath s t).length).image (fun j => (t, j))

def adjSite (s : Table) (t : Train) (j : ℕ) : ℕ :=
  (adjPath s t).getD j 0

def adjLeg (a b : ℕ) : Fin 15 :=
  ⟨min 14 (min a b), by omega⟩

def adjTravel (d : Input ()) (s : Table) (t : Train) (j : ℕ) : ℝ :=
  let a := adjSite s t j
  let b := adjSite s t (j + 1)
  if a = b then 205 else d.running (decide (a < b)) (adjLeg a b) + 25

def adjTime (d : Input ()) (s : Table) (e : Event) : ℝ :=
  (adjJob s e.1).eta -
    (Finset.sum (Finset.range (adjControl s e.1))
      (fun l => adjTravel d s e.1 l)) +
    Finset.sum (Finset.range e.2) (fun l => adjTravel d s e.1 l)

def adjDirection (s : Table) (e : Event) : Bool :=
  if (adjJob s e.1).phase = .loop ∧ e.2 < adjControl s e.1
  then !e.1.1 else e.1.1

def adjRefTable (d : Input ()) : Table :=
  fun r => (d.referenceEta r).map (fun eta => ⟨.regular, eta, 0, 0⟩)

def adjStation (v : ℕ) : Station := ⟨min 15 v, by omega⟩

def adjSame (s : Table) (e f : Event) : Prop :=
  adjDirection s e = adjDirection s f ∧
    adjSite s e.1 e.2 = adjSite s f.1 f.2

def adjRecent {α : Type} (test : α → Prop) (atTime : α → ℝ) : Option α :=
  if h : ∃ a, test a ∧ ∀ b, test b → atTime b ≤ atTime a
  then some (Classical.choose h) else none

def adjPrev (d : Input ()) (s : Table) (start : ℝ) (e : Event) :
    Option Event :=
  adjRecent (fun f => f ∈ adjEvents s ∧ adjSame s e f ∧
    start ≤ adjTime d s f ∧ adjTime d s f < adjTime d s e) (adjTime d s)

def adjCrosses (o v : Station) : Bool :=
  (o.val < 10) != (v.val < 10)

def adjInflow (d : Input ()) (normal weight : Bool) (r : Bool)
    (o v : Station) (a b : ℝ) : ℝ :=
  let slice := fun (l h : ℝ) => if l < h then
    (if weight then (h - l) * (b - (l + h) / 2) else h - l) else 0
  ∑ n : Fin d.minutes,
    let lo := max a (60 * (n.val : ℝ))
    let hi := min b (60 * (n.val + 1 : ℝ))
    let diverted := if !normal && adjCrosses o v then
      slice (max lo d.interruption) (min hi (d.interruption + d.duration))
      else 0
    d.normalOD n r o v / 60 * (slice lo hi - diverted)

def adjWaiting (d : Input ()) (s : Table) (tr : Trace)
    (start : ℝ) (initial : Bool → Station → Station → ℝ)
    (normal area : Bool) (e : Event) (v : Station) : ℝ :=
  let r := adjDirection s e
  let o := adjStation (adjSite s e.1 e.2)
  let pr := adjPrev d s start e
  let a := (pr.map (adjTime d s)).getD start
  let b := adjTime d s e
  let left := (pr.map (fun f => tr.left f v)).getD (initial r o v)
  (if area then (b - a) * left else left) +
    adjInflow d normal area r o v a b

def adjReach (s : Table) (e : Event) (v : Station) : Prop :=
  let o := adjSite s e.1 e.2
  (if adjDirection s e then o < v.val else v.val < o) ∧
  (∃ j, e.2 < j ∧ j < (adjPath s e.1).length ∧
    adjSite s e.1 j = v.val) ∧
  ((adjJob s e.1).phase = .loop → (v.val < 10 ↔ o < 10))

def adjCarried (d : Input ()) (s : Table) (tr : Trace)
    (start : ℝ) (e : Event) (v : Station) : ℝ :=
  if e.2 = 0 ∨ v.val = adjSite s e.1 e.2 ∨
    adjTime d s (e.1, e.2 - 1) < start then 0
  else tr.onboard (e.1, e.2 - 1) v

def adjReplay (d : Input ()) (s : Table) (tr : Trace) (start : ℝ)
    (initial : Bool → Station → Station → ℝ) (normal : Bool) : Prop :=
  ∀ e ∈ adjEvents s, start ≤ adjTime d s e →
    let before := adjWaiting d s tr start initial normal false e
    let aboard := adjCarried d s tr start e
    let count := ∑ v, if adjReach s e v then before v else 0
    let share := if 0 < count then
      min 1 ((d.capacity - ∑ v, aboard v) / count) else 0
    (0 ≤ ∑ v, tr.onboard e v) ∧
    (∑ v, tr.onboard e v) ≤ d.capacity ∧
    ∀ v, let boarding := if adjReach s e v then share * before v else 0
         tr.left e v = before v - boarding ∧ 0 ≤ tr.left e v ∧
         tr.onboard e v = aboard v + boarding ∧ 0 ≤ tr.onboard e v

def adjQueues (d : Input ()) (tr : Trace)
    (r : Bool) (o v : Station) : ℝ :=
  let s := adjRefTable d
  let prevEvent := adjRecent
    (fun f => f ∈ adjEvents s ∧ adjDirection s f = r ∧
      adjSite s f.1 f.2 = o.val ∧
      0 ≤ adjTime d s f ∧ adjTime d s f ≤ d.interruption)
    (adjTime d s)
  (prevEvent.map (fun f => tr.left f v)).getD 0 +
    adjInflow d true false r o v
      ((prevEvent.map (adjTime d s)).getD 0) d.interruption

def adjDispatch (d : Input ()) (s : Table) (t : Train) : Prop :=
  let a := adjJob s t
  let bars := d.earliest t.1
  let previous := if t.2 = 0 then d.interruption - 100
    else (adjJob s (t.1, t.2 - 1)).eta
  a.eta = previous + a.headway ∧
  (∃ n : Fin 9, a.headway = 100 + 50 * (n.val : ℝ)) ∧
  (if t.2 < bars.length then
     a.phase = .initial ∧ a.car = d.disruptedCar t.1 t.2 ∧
     a.eta ≥ bars.getD t.2 0 + 205 ∧
     (0 < t.2 → a.eta ≥ bars.getD (t.2 - 1) 0 + 385) ∧
     a.eta ≤ bars.getD (bars.length - 1) 0 + 705 -
       100 * ((bars.length - t.2 : ℕ) : ℝ)
   else if a.eta - 205 < d.interruption + d.duration then
     a.phase = .loop ∧ 180 ≤ a.headway
   else a.phase = .regular)

def adjRules (d : Input ()) (s : Table) : Prop :=
  (∀ r, (d.earliest r).length < (s r).length) ∧
  (∀ t ∈ adjTrains s, adjDispatch d s t) ∧
  (∀ t ∈ adjTrains s, ∀ u ∈ adjTrains s, t.1 = u.1 → t.2 < u.2 →
    (adjJob s t).phase ≠ .regular → (adjJob s u).phase ≠ .regular →
    (adjJob s t).eta - 25 ≤ (adjJob s u).eta - 205) ∧
  (∀ e ∈ adjEvents s, d.interruption ≤ adjTime d s e ∧
    (e.2 + 1 < (adjPath s e.1).length →
      min (adjSite s e.1 e.2) (adjSite s e.1 (e.2 + 1)) = 9 →
      max (adjSite s e.1 e.2) (adjSite s e.1 (e.2 + 1)) = 10 →
      d.interruption + d.duration ≤ adjTime d s e)) ∧
  ∀ e ∈ adjEvents s, ∀ f ∈ adjEvents s, e ≠ f → adjSame s e f →
    100 ≤ |adjTime d s e - adjTime d s f|

def adjFinish (s : Table) (t : Train) : Event :=
  (t, (adjPath s t).length - 1)

def adjPrevious (s : Table) (rank : Train → ℕ) (t : Train) (c : Car) :
    Option Train :=
  adjRecent (fun u => u ∈ adjTrains s ∧ rank u < rank t ∧
    (adjJob s u).car = c) (fun u => (rank u : ℝ))

def adjLoc (d : Input ()) (s : Table) (rank : Train → ℕ)
    (t : Train) (c : Car) : ℕ :=
  ((adjPrevious s rank t c).map
    (fun u => adjSite s u (adjFinish s u).2)).getD (d.initialLocation c)

def adjReady (d : Input ()) (s : Table) (rank : Train → ℕ)
    (t : Train) (c : Car) : ℝ :=
  ((adjPrevious s rank t c).map
    (fun u => adjTime d s (adjFinish s u) +
      d.preparation (decide (0 < adjSite s u (adjFinish s u).2)))).getD
    (d.available c)

def adjVehicle (d : Input ()) (s : Table) (rank : Train → ℕ) : Prop :=
  (∀ t ∈ adjTrains s, ∀ u ∈ adjTrains s, t ≠ u → rank t ≠ rank u) ∧
  (∀ t ∈ adjTrains s, ∀ u ∈ adjTrains s,
    adjTime d s (t, 0) < adjTime d s (u, 0) → rank t < rank u) ∧
  ∀ t ∈ adjTrains s,
    let car := (adjJob s t).car
    adjLoc d s rank t car = adjSite s t 0 ∧
    adjReady d s rank t car ≤ adjTime d s (t, 0) ∧
    ((adjJob s t).phase ≠ .initial →
      ∀ c, adjLoc d s rank t c = adjSite s t 0 →
        adjReady d s rank t car ≤ adjReady d s rank t c)

def adjTerminal (d : Input ()) (s : Table) (tr base : Trace) : Prop :=
  (∀ t ∈ adjTrains s, ∀ v, tr.onboard (adjFinish s t) v = 0) ∧
  ∀ r : Bool, let t := (r, (s r).length - 1)
    (adjJob s t).phase = .regular ∧
    ∃ j, j < (d.referenceEta r).length ∧
      (adjJob s t).eta = (d.referenceEta r).getD j 0 ∧
      ∀ l, l < (adjPath s t).length →
        (∑ v, tr.left (t, l) v) ≤ ∑ v, base.left ((r, j), l) v

def adjCost (d : Input ()) (s : Table) (tr base : Trace) : ℝ :=
  let w := Finset.sum (adjEvents s) (fun e =>
    ∑ v, adjWaiting d s tr d.interruption (adjQueues d base) false true e v)
  let motion := Finset.sum (adjEvents s) (fun e =>
    if e.2 + 1 < (adjPath s e.1).length ∧
      adjSite s e.1 e.2 ≠ adjSite s e.1 (e.2 + 1) then
      let sectionId := adjLeg (adjSite s e.1 e.2) (adjSite s e.1 (e.2 + 1))
      d.energyPrice * d.energy sectionId *
        (d.trainMass + d.passengerMass * ∑ v, tr.onboard e v) +
      d.distanceCost * d.distance sectionId +
      d.timeCost * (adjTime d s (e.1, e.2 + 1) - adjTime d s e)
    else 0)
  d.waitingCost * w / 3600 + motion +
    Finset.sum (adjTrains s) (fun t =>
      if (adjJob s t).phase ≠ .regular then d.shortCost else 0)

theorem adjFeasibleBridge (d : Input ()) (x : Run ()) :
    (WholeReference.model ()).feasible d x ↔
    (adjRules d x.plan.timetable ∧
     adjVehicle d x.plan.timetable x.rank ∧
     adjReplay d (adjRefTable d) x.normal 0 (fun _ _ _ => 0) true ∧
     adjReplay d x.plan.timetable x.actual d.interruption
       (adjQueues d x.normal) false ∧
     adjTerminal d x.plan.timetable x.actual x.normal) :=
  Iff.rfl

theorem adjCostBridge (d : Input ()) (x : Run ()) :
    (WholeReference.model ()).value d x =
      -adjCost d x.plan.timetable x.actual x.normal := rfl

theorem adjMember (t : Train) :
    t ∈ adjTrains adjTable ↔ t.2 < 2 := by
  rcases t with ⟨r, k⟩
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hq
    cases he
    exact Finset.mem_range.mp hi
  · intro h
    apply Finset.mem_biUnion.mpr
    refine ⟨r, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr h, rfl⟩

theorem adjFour {t : Train} (ht : t ∈ adjTrains adjTable) :
    t = (true, 0) ∨ t = (false, 0) ∨
    t = (true, 1) ∨ t = (false, 1) := by
  rcases t with ⟨r, k⟩
  have hk : k < 2 := (adjMember _).mp ht
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> cases r <;> simp

theorem adjEventMember {t : Train} {j : ℕ}
    (h : (t, j) ∈ adjEvents adjTable) :
    t ∈ adjTrains adjTable ∧ j < (adjPath adjTable t).length := by
  obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp h
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  cases he
  exact ⟨hu, Finset.mem_range.mp hi⟩

def adjLen (t : Train) : ℕ :=
  if t.2 = 0 then (if t.1 then 6 else 10) else 16

def adjIndex (t : Train) (j : ℕ) : ℕ :=
  if t.1 then (if t.2 = 0 then 10 + j else j)
  else (if t.2 = 0 then 9 - j else 15 - j)

def adjStart (t : Train) : ℝ :=
  if t.2 = 0 then 250 else if t.1 then 450 else 570

theorem adjLength {t : Train} (ht : t ∈ adjTrains adjTable) :
    (adjPath adjTable t).length = adjLen t := by
  rcases adjFour ht with rfl | rfl | rfl | rfl <;> rfl

theorem adjPositiveLength {t : Train} (ht : t ∈ adjTrains adjTable) :
    0 < (adjPath adjTable t).length := by
  rw [adjLength ht]
  rcases adjFour ht with rfl | rfl | rfl | rfl <;> decide

theorem adjSiteFormula {t : Train} {j : ℕ}
    (ht : t ∈ adjTrains adjTable) (hj : j < (adjPath adjTable t).length) :
    adjSite adjTable t j = adjIndex t j := by
  rcases adjFour ht with rfl | rfl | rfl | rfl
  · change j < 6 at hj
    interval_cases j <;> rfl
  · change j < 10 at hj
    interval_cases j <;> rfl
  · change j < 16 at hj
    interval_cases j <;> rfl
  · change j < 16 at hj
    interval_cases j <;> rfl

theorem adjTravelThirty {t : Train} {j : ℕ}
    (ht : t ∈ adjTrains adjTable)
    (hj : j + 1 < (adjPath adjTable t).length) :
    adjTravel adjData adjTable t j = 30 := by
  have h0 : j < (adjPath adjTable t).length := by omega
  have hn : adjSite adjTable t j ≠ adjSite adjTable t (j + 1) := by
    rw [adjSiteFormula ht h0, adjSiteFormula ht hj]
    rw [adjLength ht] at hj
    rcases adjFour ht with rfl | rfl | rfl | rfl <;>
      simp [adjIndex, adjLen] at hj ⊢ <;> omega
  change (if adjSite adjTable t j = adjSite adjTable t (j + 1)
    then (205 : ℝ) else 5 + 25) = 30
  rw [if_neg hn]
  norm_num

theorem adjTravelSum {t : Train} (ht : t ∈ adjTrains adjTable)
    {n : ℕ} (hn : n < (adjPath adjTable t).length) :
    Finset.sum (Finset.range n) (fun j => adjTravel adjData adjTable t j) =
      (n : ℝ) * 30 := by
  calc
    _ = Finset.sum (Finset.range n) (fun _ => (30 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Finset.mem_range.mp hj
      exact adjTravelThirty ht (by omega)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem adjControlBound {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjControl adjTable t < (adjPath adjTable t).length := by
  rcases adjFour ht with rfl | rfl | rfl | rfl
  · change 0 < 6
    decide
  · change 0 < 10
    decide
  · change 10 < 16
    decide
  · change 6 < 16
    decide

theorem adjStartFormula {t : Train} (ht : t ∈ adjTrains adjTable) :
    (adjJob adjTable t).eta - (adjControl adjTable t : ℝ) * 30 =
      adjStart t := by
  rcases adjFour ht with rfl | rfl | rfl | rfl
  · change (250 : ℝ) - ((0 : ℕ) : ℝ) * 30 = 250
    norm_num
  · change (250 : ℝ) - ((0 : ℕ) : ℝ) * 30 = 250
    norm_num
  · change (750 : ℝ) - ((10 : ℕ) : ℝ) * 30 = 450
    norm_num
  · change (750 : ℝ) - ((6 : ℕ) : ℝ) * 30 = 570
    norm_num

theorem adjTimeFormula {t : Train} {j : ℕ}
    (ht : t ∈ adjTrains adjTable) (hj : j < (adjPath adjTable t).length) :
    adjTime adjData adjTable (t, j) = adjStart t + (j : ℝ) * 30 := by
  change (adjJob adjTable t).eta -
    Finset.sum (Finset.range (adjControl adjTable t))
      (fun l => adjTravel adjData adjTable t l) +
    Finset.sum (Finset.range j) (fun l => adjTravel adjData adjTable t l) = _
  rw [adjTravelSum ht (adjControlBound ht), adjTravelSum ht hj,
    adjStartFormula ht]

theorem adjTimeZero {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjTime adjData adjTable (t, 0) = adjStart t := by
  rw [adjTimeFormula ht (adjPositiveLength ht)]
  simp

theorem adjFinishLower {t : Train} (ht : t ∈ adjTrains adjTable) :
    400 ≤ adjTime adjData adjTable (adjFinish adjTable t) := by
  have hp := adjPositiveLength ht
  have hj : (adjPath adjTable t).length - 1 < (adjPath adjTable t).length :=
    by omega
  unfold adjFinish
  rw [adjTimeFormula ht hj, adjLength ht]
  rcases adjFour ht with rfl | rfl | rfl | rfl <;>
    norm_num [adjStart, adjLen]

theorem adjDirectionFormula {t : Train} (ht : t ∈ adjTrains adjTable)
    (j : ℕ) : adjDirection adjTable (t, j) = t.1 := by
  have hn : (adjJob adjTable t).phase ≠ .loop := by
    rcases adjFour ht with rfl | rfl | rfl | rfl
    · exact Phase.noConfusion
    · exact Phase.noConfusion
    · exact Phase.noConfusion
    · exact Phase.noConfusion
  change (if (adjJob adjTable t).phase = .loop ∧
    j < adjControl adjTable t then !t.1 else t.1) = t.1
  exact if_neg (fun h => hn h.1)

theorem adjDispatchProof {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjDispatch adjData adjTable t := by
  rcases t with ⟨r, k⟩
  have hk : k < 2 := (adjMember _).mp ht
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · refine ⟨?_, ⟨⟨5, by decide⟩, ?_⟩, ?_⟩
    · change (250 : ℝ) = 0 - 100 + 350
      norm_num
    · change (350 : ℝ) = 100 + 50 * ((5 : ℕ) : ℝ)
      norm_num
    · change Phase.initial = Phase.initial ∧
        adjInitialCar r = adjInitialCar r ∧
        (250 : ℝ) ≥ 0 + 205 ∧
        (0 < (0 : ℕ) → (250 : ℝ) ≥ 0 + 385) ∧
        (250 : ℝ) ≤ 0 + 705 - 100 * (((1 : ℕ) - 0 : ℕ) : ℝ)
      norm_num
  · refine ⟨?_, ⟨⟨8, by decide⟩, ?_⟩, ?_⟩
    · change (750 : ℝ) = 250 + 500
      norm_num
    · change (500 : ℝ) = 100 + 50 * ((8 : ℕ) : ℝ)
      norm_num
    · change (if (750 : ℝ) - 205 < 0 + 100 then
          Phase.regular = Phase.loop ∧ (180 : ℝ) ≤ 500
        else Phase.regular = Phase.regular)
      norm_num

theorem adjSiteInjective {t : Train} {i j : ℕ}
    (ht : t ∈ adjTrains adjTable)
    (hi : i < (adjPath adjTable t).length)
    (hj : j < (adjPath adjTable t).length)
    (hs : adjSite adjTable t i = adjSite adjTable t j) : i = j := by
  rw [adjSiteFormula ht hi, adjSiteFormula ht hj] at hs
  rw [adjLength ht] at hi hj
  rcases adjFour ht with rfl | rfl | rfl | rfl <;>
    simp [adjIndex, adjLen] at hi hj hs <;> omega

theorem adjGapCalculation (r : Bool) (i j : ℕ)
    (hi : i < (adjPath adjTable (r, 0)).length)
    (hj : j < (adjPath adjTable (r, 1)).length)
    (hs : adjSite adjTable (r, 0) i = adjSite adjTable (r, 1) j) :
    adjTime adjData adjTable ((r, 1), j) -
      adjTime adjData adjTable ((r, 0), i) = 500 := by
  have h0 : (r, 0) ∈ adjTrains adjTable := (adjMember _).mpr (by
    change (0 : ℕ) < 2
    decide)
  have h1 : (r, 1) ∈ adjTrains adjTable := (adjMember _).mpr (by
    change (1 : ℕ) < 2
    decide)
  rw [adjTimeFormula h1 hj, adjTimeFormula h0 hi]
  rw [adjSiteFormula h0 hi, adjSiteFormula h1 hj] at hs
  cases r
  · change i < 10 at hi
    change j < 16 at hj
    change 9 - i = 15 - j at hs
    have he : j = i + 6 := by omega
    rw [he, Nat.cast_add]
    norm_num [adjStart]
    ring
  · change 10 + i = j at hs
    rw [← hs, Nat.cast_add]
    norm_num [adjStart]
    ring

theorem adjPlatformGap {e f : Event}
    (he : e ∈ adjEvents adjTable) (hf : f ∈ adjEvents adjTable)
    (hne : e ≠ f) (hs : adjSame adjTable e f) :
    100 ≤ |adjTime adjData adjTable e - adjTime adjData adjTable f| := by
  rcases e with ⟨⟨r, k⟩, i⟩
  rcases f with ⟨⟨q, l⟩, j⟩
  obtain ⟨ht, hi⟩ := adjEventMember he
  obtain ⟨hu, hj⟩ := adjEventMember hf
  obtain ⟨hd, hsite⟩ := hs
  rw [adjDirectionFormula ht, adjDirectionFormula hu] at hd
  change r = q at hd
  subst q
  change adjSite adjTable (r, k) i = adjSite adjTable (r, l) j at hsite
  have hk : k < 2 := (adjMember _).mp ht
  have hl : l < 2 := (adjMember _).mp hu
  by_cases hkl : k = l
  · subst l
    have hij := adjSiteInjective ht hi hj hsite
    subst j
    exact (hne rfl).elim
  · have h : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_sub_comm, adjGapCalculation r i j hi hj hsite]
      norm_num
    · rw [adjGapCalculation r j i hj hi hsite.symm]
      norm_num

theorem adjRulesProof : adjRules adjData adjTable := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    change 1 < 2
    decide
  · intro t ht
    exact adjDispatchProof ht
  · intro t ht u hu _ hlt _ hphase
    have hbound := (adjMember u).mp hu
    have hu1 : u.2 = 1 := by omega
    rcases u with ⟨r, k⟩
    change k = 1 at hu1
    subst k
    exact (hphase rfl).elim
  · rintro ⟨t, j⟩ he
    obtain ⟨ht, hj⟩ := adjEventMember he
    have hstart : (250 : ℝ) ≤ adjStart t := by
      rcases adjFour ht with rfl | rfl | rfl | rfl <;> norm_num [adjStart]
    have hmul : (0 : ℝ) ≤ (j : ℝ) * 30 :=
      mul_nonneg (Nat.cast_nonneg _) (by norm_num)
    have htime := adjTimeFormula ht hj
    constructor
    · change (0 : ℝ) ≤ adjTime adjData adjTable (t, j)
      linarith
    · intro _ _ _
      change (0 : ℝ) + 100 ≤ adjTime adjData adjTable (t, j)
      linarith
  · intro e he f hf hne hs
    exact adjPlatformGap he hf hne hs

theorem adjRankInjective {t u : Train} (h : adjRank t = adjRank u) :
    t = u := by
  rcases t with ⟨r, k⟩
  rcases u with ⟨q, l⟩
  cases r <;> cases q <;> simp [adjRank] at h ⊢ <;> omega

theorem adjCarRank {t : Train} (ht : t ∈ adjTrains adjTable) :
    (adjJob adjTable t).car.val = adjRank t := by
  rcases adjFour ht with rfl | rfl | rfl | rfl <;> rfl

theorem adjCarInjective {t u : Train} (ht : t ∈ adjTrains adjTable)
    (hu : u ∈ adjTrains adjTable)
    (h : (adjJob adjTable t).car = (adjJob adjTable u).car) : t = u := by
  apply adjRankInjective
  rw [← adjCarRank ht, ← adjCarRank hu, h]

theorem adjRecentHit {α : Type} {test : α → Prop} {atTime : α → ℝ} {u : α}
    (h : adjRecent test atTime = some u) : test u := by
  unfold adjRecent at h
  by_cases hp : ∃ a, test a ∧ ∀ b, test b → atTime b ≤ atTime a
  · rw [dif_pos hp] at h
    have he := Option.some.inj h
    rw [← he]
    exact (Classical.choose_spec hp).1
  · rw [dif_neg hp] at h
    contradiction

theorem adjNoPrevious {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjPrevious adjTable adjRank t (adjJob adjTable t).car = none := by
  unfold adjPrevious adjRecent
  apply dif_neg
  rintro ⟨u, ⟨hu, hlt, hc⟩, _⟩
  have he := adjCarInjective hu ht hc
  exact (ne_of_lt hlt) (congrArg adjRank he)

theorem adjOwnReady {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjReady adjData adjTable adjRank t (adjJob adjTable t).car =
      (if t = (false, 1) then (400 : ℝ) else 0) := by
  unfold adjReady
  rw [adjNoPrevious ht]
  rcases adjFour ht with rfl | rfl | rfl | rfl <;> rfl

theorem adjOwnLoc {t : Train} (ht : t ∈ adjTrains adjTable) :
    adjLoc adjData adjTable adjRank t (adjJob adjTable t).car =
      adjSite adjTable t 0 := by
  unfold adjLoc
  rw [adjNoPrevious ht]
  rcases adjFour ht with rfl | rfl | rfl | rfl <;> rfl

theorem adjOtherReady {t : Train} (c : Car)
    (hl : adjLoc adjData adjTable adjRank t c = adjSite adjTable t 0) :
    (if t = (false, 1) then (400 : ℝ) else 0) ≤
      adjReady adjData adjTable adjRank t c := by
  unfold adjLoc at hl
  unfold adjReady
  cases hp : adjPrevious adjTable adjRank t c with
  | none =>
    rw [hp] at hl
    change adjLocation c = adjSite adjTable t 0 at hl
    change (if t = (false, 1) then (400 : ℝ) else 0) ≤ adjAvailable c
    by_cases ht : t = (false, 1)
    · subst t
      change adjLocation c = 15 at hl
      have hc : c = 3 := by
        unfold adjLocation at hl
        split_ifs at hl <;> first | assumption | omega
      subst c
      rw [if_pos rfl]
      exact le_rfl
    · rw [if_neg ht]
      unfold adjAvailable
      split_ifs <;> norm_num
  | some u =>
    unfold adjPrevious at hp
    have hu := adjRecentHit hp
    have hb := adjFinishLower hu.1
    change (if t = (false, 1) then (400 : ℝ) else 0) ≤
      adjTime adjData adjTable (adjFinish adjTable u) + 0
    split_ifs <;> linarith

theorem adjVehicleProof : adjVehicle adjData adjTable adjRank := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _ u _ hne he
    exact hne (adjRankInjective he)
  · intro t ht u hu h
    rw [adjTimeZero ht, adjTimeZero hu] at h
    rcases adjFour ht with rfl | rfl | rfl | rfl <;>
      rcases adjFour hu with rfl | rfl | rfl | rfl <;>
      norm_num [adjStart, adjRank] at h ⊢
  · intro t ht
    refine ⟨adjOwnLoc ht, ?_, ?_⟩
    · rw [adjOwnReady ht, adjTimeZero ht]
      rcases adjFour ht with rfl | rfl | rfl | rfl <;>
        norm_num [adjStart]
    · intro _ c hc
      rw [adjOwnReady ht]
      exact adjOtherReady c hc

theorem adjInflowZero (normal weight r : Bool) (o v : Station) (a b : ℝ) :
    adjInflow adjData normal weight r o v a b = 0 := by
  simp [adjInflow, adjData]

theorem adjOptionZero (p : Option Event) :
    (p.map (fun _ => (0 : ℝ))).getD 0 = 0 := by
  cases p <;> rfl

theorem adjQueuesZero :
    adjQueues adjData adjZero = (fun _ _ _ => (0 : ℝ)) := by
  funext r o v
  simp only [adjQueues, adjInflowZero, add_zero]
  exact adjOptionZero _

theorem adjWaitingZero (s : Table) (start : ℝ) (normal : Bool)
    (e : Event) (v : Station) :
    adjWaiting adjData s adjZero start (fun _ _ _ => 0)
      normal false e v = 0 := by
  simp only [adjWaiting, adjInflowZero, add_zero]
  exact adjOptionZero _

theorem adjCarriedZero (s : Table) (start : ℝ) (e : Event) (v : Station) :
    adjCarried adjData s adjZero start e v = 0 := by
  simp [adjCarried, adjZero]

theorem adjReplayZero (s : Table) (start : ℝ) (normal : Bool) :
    adjReplay adjData s adjZero start (fun _ _ _ => 0) normal := by
  intro e _ _
  simp only [adjWaitingZero, adjCarriedZero]
  norm_num [adjZero, adjData]

theorem adjTerminalProof :
    adjTerminal adjData adjTable adjZero adjZero := by
  constructor
  · intro t _ v
    rfl
  · intro r
    refine ⟨rfl, 0, ?_, ?_, ?_⟩
    · change 0 < (adjRefs 750 (if r then 180 else 171)).length
      rw [(adjRefsFacts _ _).1]
      cases r <;> decide
    · change (750 : ℝ) = (adjRefs 750 (if r then 180 else 171)).getD 0 0
      cases r
      · change (750 : ℝ) = (adjRefs 750 (170 + 1)).getD 0 0
        rw [adjRefs]
        rfl
      · change (750 : ℝ) = (adjRefs 750 (179 + 1)).getD 0 0
        rw [adjRefs]
        rfl
    · intro l _
      exact le_rfl

theorem adjFeasible : (WholeReference.model ()).feasible adjData adjRun := by
  apply (adjFeasibleBridge adjData adjRun).mpr
  refine ⟨adjRulesProof, adjVehicleProof, ?_, ?_, adjTerminalProof⟩
  · exact adjReplayZero (adjRefTable adjData) 0 true
  · change adjReplay adjData adjTable adjZero 0
      (adjQueues adjData adjZero) false
    rw [adjQueuesZero]
    exact adjReplayZero adjTable 0 false

theorem adjValue : (WholeReference.model ()).value adjData adjRun = 0 := by
  rw [adjCostBridge]
  have hw : adjData.waitingCost = 0 := rfl
  have he : adjData.energyPrice = 0 := rfl
  have hd : adjData.distanceCost = 0 := rfl
  have ht : adjData.timeCost = 0 := rfl
  have hs : adjData.shortCost = 0 := rfl
  simp [adjCost, hw, he, hd, ht, hs]

theorem adjReached :
    PlanGraph.Reachable (WholeReference.model ()) adjData adjPlan 0 := by
  exact ⟨adjRun, adjFeasible, rfl, adjValue⟩

-- 原稿片段。站号和车号均作零基编号，保持原有编号顺序。
-- 车辆历史使用实际始发时刻的严格不等式，不使用参考模型的排序变量。

def frozenBefore (s : Table) (start : Train → ℝ)
    (t : Train) (c : Car) (u : Train) : Prop :=
  u ∈ adjTrains s ∧ (adjJob s u).car = c ∧ start u < start t

def frozenLastSite (s : Table) (t : Train) : ℕ :=
  adjSite s t ((adjPath s t).length - 1)

def frozenFragment (s : Table) : Prop :=
  ∃ (stock : Set Car) (tau : Train → ℕ → ℝ)
    (start finish : Train → ℝ) (available : Car → ℝ → ℝ)
    (pool : Train → Set Car),
    (∀ t ∈ adjTrains s,
      (∃ j, j < (adjPath s t).length ∧
        adjSite s t j = (if t.1 then 10 else 9) ∧
        tau t j = (adjJob s t).eta) ∧
      (∀ j, j + 1 < (adjPath s t).length →
        tau t (j + 1) = tau t j + adjTravel adjData s t j) ∧
      start t = tau t 0 ∧
      finish t = tau t ((adjPath s t).length - 1) - 25) ∧
    (∀ t ∈ adjTrains s, ∀ c,
      ((¬ ∃ u, frozenBefore s start t c u) ∧
        available c (start t) = adjAvailable c) ∨
      (∃ u, frozenBefore s start t c u ∧
        (¬ ∃ w, frozenBefore s start t c w ∧ start u < start w) ∧
        available c (start t) = finish u + 0)) ∧
    (∀ t ∈ adjTrains s, ∀ c,
      c ∈ pool t ↔
        ((c ∈ stock ∧ adjLocation c = adjSite s t 0) ∨
         (∃ u, frozenBefore s start t c u ∧
           frozenLastSite s u = adjSite s t 0)) ∧
        available c (start t) ≤ start t) ∧
    (∀ t ∈ adjTrains s,
      let a := (adjJob s t).car
      a ∈ pool t ∧
      ∀ c ∈ pool t,
        available a (start t) ≤ available c (start t) ∧
        (available a (start t) = available c (start t) → a ≤ c))

-- 可用时刻最小且在并列者中编号最小，正是 f_fifo 的双重最小值条件。
-- 证明只需其严格优先部分，因此即使放宽并列规则也无法消除反例。

theorem frozenReturnTiming (tau : Train → ℕ → ℝ)
    (start finish : Train → ℝ)
    (htrack : ∀ t ∈ adjTrains adjTable,
      (∃ j, j < (adjPath adjTable t).length ∧
        adjSite adjTable t j = (if t.1 then 10 else 9) ∧
        tau t j = (adjJob adjTable t).eta) ∧
      (∀ j, j + 1 < (adjPath adjTable t).length →
        tau t (j + 1) = tau t j + adjTravel adjData adjTable t j) ∧
      start t = tau t 0 ∧
      finish t = tau t ((adjPath adjTable t).length - 1) - 25) :
    start (true, 0) = 250 ∧ finish (true, 0) = 375 := by
  have hu : (true, 0) ∈ adjTrains adjTable :=
    (adjMember _).mpr (by decide)
  obtain ⟨⟨j, hj, hsite, heta⟩, hstep, hs, hf⟩ := htrack (true, 0) hu
  rw [adjSiteFormula hu hj] at hsite
  change 10 + j = 10 at hsite
  have hj0 : j = 0 := by omega
  subst j
  change tau (true, 0) 0 = 250 at heta
  have step (i : ℕ) (hi : i + 1 < 6) :
      tau (true, 0) (i + 1) = tau (true, 0) i + 30 := by
    rw [hstep i hi, adjTravelThirty hu hi]
  change finish (true, 0) = tau (true, 0) 5 - 25 at hf
  have h1 := step 0 (by decide)
  have h2 := step 1 (by decide)
  have h3 := step 2 (by decide)
  have h4 := step 3 (by decide)
  have h5 := step 4 (by decide)
  norm_num at h1 h2 h3 h4 h5
  constructor
  · exact hs.trans heta
  · linarith

theorem frozenImpossible : ¬ frozenFragment adjTable := by
  rintro ⟨stock, tau, start, finish, available, pool,
    htrack, havail, hpool, hfifo⟩
  have hu : (true, 0) ∈ adjTrains adjTable :=
    (adjMember _).mpr (by decide)
  have ht : (false, 1) ∈ adjTrains adjTable :=
    (adjMember _).mpr (by decide)
  obtain ⟨hsu, hfu⟩ := frozenReturnTiming tau start finish htrack
  obtain ⟨hchosen, hmin⟩ := hfifo (false, 1) ht
  change (3 : Car) ∈ pool (false, 1) at hchosen
  change ∀ c ∈ pool (false, 1),
    available 3 (start (false, 1)) ≤ available c (start (false, 1)) ∧
    (available 3 (start (false, 1)) = available c (start (false, 1)) →
      (3 : Car) ≤ c) at hmin
  have ha3 : available 3 (start (false, 1)) = 400 := by
    rcases havail (false, 1) ht 3 with h | ⟨w, hw, _, _⟩
    · exact h.2
    · have he : w = (false, 1) :=
        adjCarInjective hw.1 ht hw.2.1
      have hlt := hw.2.2
      rw [he] at hlt
      exact (lt_irrefl _ hlt).elim
  have hready3 := ((hpool (false, 1) ht 3).mp hchosen).2
  have hbefore : frozenBefore adjTable start (false, 1) 0 (true, 0) := by
    refine ⟨hu, rfl, ?_⟩
    linarith
  have ha0 : available 0 (start (false, 1)) = 375 := by
    rcases havail (false, 1) ht 0 with h | ⟨w, hw, _, he⟩
    · exact (h.1 ⟨(true, 0), hbefore⟩).elim
    · have heq : w = (true, 0) :=
        adjCarInjective hw.1 hu hw.2.1
      rw [heq, hfu] at he
      linarith
  have hcompetitor : (0 : Car) ∈ pool (false, 1) := by
    apply (hpool (false, 1) ht 0).mpr
    refine ⟨Or.inr ⟨(true, 0), hbefore, ?_⟩, ?_⟩
    · rfl
    · linarith
  have hbad := (hmin 0 hcompetitor).1
  linarith

-- 仅在这个已固定的合法输入和公开计划上要求保留原稿片段。
-- 对候选模型的其他输入、其他计划、目标实现和私有提升类型均不作假设。

def preservesFrozenFragment
    (m : ModelJudge.Model (Input ()) (Plan ()) (Value ())) : Prop :=
  ∀ x : m.Raw adjData, m.feasible adjData x →
    m.observe adjData x = adjPlan →
    frozenFragment (m.observe adjData x).timetable

theorem verified :
    (WholeReference.model ()).accepts adjData ∧
    (WholeReference.model ()).feasible adjData adjRun ∧
    (WholeReference.model ()).observe adjData adjRun = adjPlan ∧
    (WholeReference.model ()).value adjData adjRun = 0 ∧
    PlanGraph.Reachable (WholeReference.model ()) adjData adjPlan 0 ∧
    ¬ frozenFragment adjTable ∧
    ∀ m : ModelJudge.Model (Input ()) (Plan ()) (Value ()),
      preservesFrozenFragment m →
      (∀ z : ℝ, ¬ PlanGraph.Reachable m adjData adjPlan z) ∧
      ¬ PlanGraph.Equivalent (WholeReference.model ()) m := by
  refine ⟨adjAccepted, adjFeasible, rfl, adjValue, adjReached,
    frozenImpossible, ?_⟩
  intro m hm
  have hexclude : ∀ z : ℝ, ¬ PlanGraph.Reachable m adjData adjPlan z := by
    intro z hz
    obtain ⟨x, hx, hp, _⟩ := hz
    have h := hm x hx hp
    rw [hp] at h
    exact frozenImpossible h
  refine ⟨hexclude, ?_⟩
  intro heq
  exact hexclude 0 ((heq.2 adjData adjAccepted adjPlan 0).mp adjReached)

end
#check _root_.verified
#print axioms verified
