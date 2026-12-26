import ModelJudge
import Mathlib.Data.List.Sort
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace RenewalMaintenance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  days : Nat
  components : Nat
  units : Nat
  prediction : Nat
  control : Nat
  extraSlots : Nat
  extraTariffs : Nat
  extraClusters : Nat
abbrev C (p : Parameter) := Fin p.components
abbrev U (p : Parameter) := Fin p.units
abbrev Tariff (p : Parameter) := Fin (p.extraTariffs+1)
abbrev Slot (p : Parameter) := Fin (p.extraSlots+1)
abbrev Cluster (p : Parameter) := Fin (p.extraClusters+1)
abbrev Severity (p : Parameter) := U p → ℝ
abbrev Strategic (p : Parameter) := C p → Option (Fin p.control)
structure Span where
  lo : ℝ
  hi : ℝ
  deriving DecidableEq
structure Input (p : Parameter) where
  component : U p → C p
  initial : U p → ℝ
  position : U p → ℝ
  renewed : C p → ℝ
  natural : C p → ℝ
  renewal : C p → Bool → ℝ
  deterioration : C p → Bool → ℝ → ℝ
  reference : C p → ℝ
  limit : C p → ℝ
  renewalCost : C p → ℝ
  slow : C p → ℝ
  fast : C p → ℝ
  eta : ℝ
  costScale : ℝ
  crew : Nat
  boundary : Fin (p.extraTariffs+2) → ℝ
  traffic : Tariff p → ℝ
  minSlot : ℝ
  timeGap : ℝ
  setup : ℝ
  slotFee : ℝ
  slotWeight : ℝ
  trackMin : ℝ
  trackMax : ℝ
  minLength : ℝ
  maxLength : ℝ
  geometryGap : ℝ
  onSpeed : ℝ
  offSpeed : ℝ
  startTime : ℝ
  stopTime : ℝ
  reward : ℝ
  feedback : ℝ
def avg {p : Parameter} (d : Input p) (w : Severity p) (c : C p) :=
  let us := Finset.univ.filter fun u => d.component u=c
  (∑ u ∈ us, w u)/(us.card:ℝ)
def cond {p : Parameter} (d : Input p) (x : Severity p) (h : Strategic p) (c : C p) (fast : Bool) : Nat → ℝ
  | 0 => avg d x c
  | n+1 => if (h c).map Fin.val=some n then d.renewal c fast
      else d.deterioration c fast (cond d x h c fast n)
def healthy {p : Parameter} (d : Input p) (x : Severity p) (h : Strategic p) (c : C p) (fast : Bool) :=
  ∀ t : Fin p.prediction, cond d x h c fast (t.val+1) ≤ d.limit c
attribute [local instance] Classical.propDecidable
def highOK {p : Parameter} (d : Input p) (x : Severity p) (h : Strategic p) :=
  (∀ t : Fin p.control, (Finset.univ.filter fun c => h c=some t).card ≤ d.crew) ∧
  d.eta ≤ ∏ c, ((if healthy d x h c false then d.slow c else 0)+(if healthy d x h c true then d.fast c else 0))
def highCost {p : Parameter} (d : Input p) (x : Severity p) (h : Strategic p) :=
  ∑ c, ((∑ t : Fin p.prediction, (d.slow c*|cond d x h c false (t.val+1)-d.reference c|+
      d.fast c*|cond d x h c true (t.val+1)-d.reference c|)) + if (h c).isSome then d.costScale*d.renewalCost c else 0)
def lineEnd {p : Parameter} (d : Input p) := d.boundary (Fin.last _)
abbrev Slots (p : Parameter) := Slot p → Span
abbrev Clusters (p : Parameter) := Cluster p → Span
def midOK {p : Parameter} (d : Input p) (need : ℝ) (m : Slots p) :=
  d.boundary 0 ≤ (m 0).lo ∧ (m (Fin.last _)).hi ≤ lineEnd d+2*(p.extraSlots+1:ℝ)*d.minSlot ∧
  (∀ i, d.minSlot ≤ (m i).hi-(m i).lo ∧ ((m i).lo ≤ lineEnd d → (m i).hi ≤ lineEnd d)) ∧
  (∀ i j, i.val+1=j.val → j.val ≤ p.extraTariffs → (m i).hi+d.timeGap ≤ (m j).lo) ∧
  need ≤ ∑ i, if (m i).hi ≤ lineEnd d then (m i).hi-(m i).lo-d.setup else 0
def midCost {p : Parameter} (d : Input p) (m : Slots p) :=
  ∑ i, ((∑ j : Tariff p, d.traffic j*(max (min (d.boundary j.succ) (m i).hi) (d.boundary j.castSucc)-
    min (max (d.boundary j.castSucc) (m i).lo) (d.boundary j.succ)))+
    if (m i).hi ≤ lineEnd d then d.slotWeight*d.slotFee else 0)
def duration {p : Parameter} (d : Input p) (a : Clusters p) :=
  (∑ i, if (a i).hi ≤ d.trackMax then ((a i).hi-(a i).lo)/d.onSpeed+d.startTime+d.stopTime else 0)+
  (∑ i : Cluster p, ∑ j : Cluster p, if i.val+1=j.val ∧ (a i).hi ≤ d.trackMax
    then ((a j).lo-(a i).hi)/d.offSpeed else 0)
def lowOK {p : Parameter} (d : Input p) (available : ℝ) (a : Clusters p) :=
  d.trackMin ≤ (a 0).lo ∧ (a (Fin.last _)).hi ≤ d.trackMax+2*(p.extraClusters+1:ℝ)*(d.minLength+d.geometryGap) ∧
  (∀ i, d.minLength ≤ (a i).hi-(a i).lo ∧ (a i).hi-(a i).lo ≤ d.maxLength ∧
    ((a i).lo ≤ d.trackMax ↔ (a i).hi ≤ d.trackMax)) ∧
  (∀ i j, i.val+1=j.val → d.geometryGap ≤ (a j).lo-(a i).hi) ∧ duration d a+d.setup ≤ available
def covered (s : Span) (v : ℝ) := s.lo ≤ v ∧ v ≤ s.hi
def lowValue {p : Parameter} (d : Input p) (w : Severity p) (eligible : Finset (U p)) (a : Clusters p) :=
  ∑ i, ((∑ u ∈ eligible, if covered (a i) (d.position u) then w u else 0)+if d.trackMax < (a i).hi then d.reward else 0)
def greedy {p : Parameter} (d : Input p) : Nat → Finset (U p) → List Span
  | 0,_ => []
  | n+1,us => if us=∅ then [] else
    let left := sInf (d.position '' (us : Set (U p)))
    let reach := us.filter fun u => d.position u ≤ left+d.maxLength
    let right := sSup (d.position '' (reach : Set (U p)))
    let span : Span := ⟨min left (d.trackMax-d.minLength),min d.trackMax (max (left+d.minLength) right)⟩
    span :: greedy d n (us.filter fun u => span.hi<d.position u)
def estimate {p : Parameter} (d : Input p) (eligible : Finset (U p)) :=
  let cover := greedy d p.units eligible
  let a : Clusters p := fun i =>
    let start := d.trackMax+d.geometryGap+(i.val-cover.length:Nat)*(d.minLength+d.geometryGap)
    (cover.get? i.val).getD ⟨start,start+d.minLength⟩
  duration d a
structure Trial (p : Parameter) where
  slots : Slots p
  clusters : Slot p → Clusters p
def remaining {p : Parameter} (d : Input p) (us : Finset (U p)) (t : Trial p) (prior : Nat) :=
  us.filter fun u => ¬ ∃ (s : Slot p) (i : Cluster p), s.val<prior ∧ (t.slots s).hi ≤ lineEnd d ∧ covered (t.clusters s i) (d.position u)
def earlier {p : Parameter} (t : Trial p) (s r : Slot p) :=
  (t.slots s).lo < (t.slots r).lo ∨ ((t.slots s).lo = (t.slots r).lo ∧ s.val < r.val)
def enabled {p : Parameter} (d : Input p) (t : Trial p) :=
  ((List.finRange (p.extraSlots+1)).filter (fun s => decide ((t.slots s).hi ≤ lineEnd d))).mergeSort
    (fun i j => decide (¬earlier t j i))
def unserved {p : Parameter} (d : Input p) (us : Finset (U p)) (t : Trial p) (r : Slot p) :=
  us.filter fun u => ¬ ∃ (s : Slot p) (i : Cluster p), earlier t s r ∧ (t.slots s).hi ≤ lineEnd d ∧
    covered (t.clusters s i) (d.position u)
def trialOK {p : Parameter} (d : Input p) (w : Severity p) (us : Finset (U p)) (need : ℝ) (t : Trial p) :=
  midOK d need t.slots ∧ (∀ m, midOK d need m → midCost d t.slots ≤ midCost d m) ∧
  ∀ s, (t.slots s).hi ≤ lineEnd d →
    let available := (t.slots s).hi-(t.slots s).lo
    let prior := unserved d us t s
    lowOK d available (t.clusters s) ∧ ∀ a, lowOK d available a →
      lowValue d w prior a ≤ lowValue d w prior (t.clusters s)
def iterate {p : Parameter} (d : Input p) (w : Severity p) (us : Finset (U p)) :
    ℝ → List (Trial p) → Finset (U p) → Prop
  | _,[],_ => False
  | need,t::ts,treated =>
    let rem := remaining d us t (p.extraSlots+1)
    let extra := (rem.card:ℝ)/us.card*(d.trackMax-d.trackMin)/d.onSpeed
    let again := rem ≠ ∅ ∧ (∑ u ∈ rem, w u)/(∑ u ∈ us, w u) > d.feedback*extra
    trialOK d w us need t ∧ (if again then iterate d w us (need+extra) ts treated else ts=[] ∧ treated=us \ rem)
structure Daily (p : Parameter) where
  high : Strategic p
  trials : List (Trial p)
  treated : Finset (U p)
def eligibleSet {p : Parameter} (d : Input p) (h : Strategic p) := Finset.univ.filter fun u => (h (d.component u)).map Fin.val=some 0
def nextSeverity {p : Parameter} (d : Input p) (x : Severity p) (a : Daily p) : Severity p :=
  fun u => if u ∈ a.treated then d.renewed (d.component u) else x u+d.natural (d.component u)
def execute {p : Parameter} (d : Input p) : Nat → Severity p → List (Daily p) → Prop
  | 0,_,ls => ls=[]
  | _+1,w,[] => ¬ ∃ h, highOK d w h
  | n+1,w,a::as =>
    let us := eligibleSet d a.high
    highOK d w a.high ∧ (∀ h, highOK d w h → highCost d w a.high ≤ highCost d w h) ∧
    (if us=∅ then a.trials=[] ∧ a.treated=∅ else
      (greedy d p.units us).length ≤ p.extraClusters+1 ∧ (∑ u ∈ us, w u) ≠ 0 ∧ iterate d w us (estimate d us) a.trials a.treated) ∧
    execute d n (nextSeverity d w a) as
abbrev Plan (p : Parameter) := List (Daily p)
abbrev Value := List (ℝ × List (ℝ × List ℝ))
def values {p : Parameter} (d : Input p) : Severity p → Plan p → Value
  | _,[] => []
  | w,a::as =>
    let us := eligibleSet d a.high
    let entries := a.trials.map fun t => (midCost d t.slots, (enabled d t).map fun s => lowValue d w (unserved d us t s) (t.clusters s))
    (highCost d w a.high,entries)::values d (nextSeverity d w a) as
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) Value where
  Raw := fun _ => Plan p
  accepts := fun d => 0<p.control ∧ p.control ≤ p.prediction ∧ (∀ c, 0 ≤ d.slow c ∧ 0 ≤ d.fast c ∧ d.slow c+d.fast c=1) ∧
    0<d.eta ∧ d.eta<1 ∧ 0<d.onSpeed ∧ 0<d.offSpeed ∧ 0<d.minLength ∧ d.minLength ≤ d.maxLength ∧
    0<d.minSlot ∧ 0<d.timeGap ∧ 0<d.geometryGap ∧ (∀ c, ∃ u, d.component u=c) ∧
    (∀ u, d.trackMin ≤ d.position u ∧ d.position u ≤ d.trackMax) ∧
    p.extraTariffs ≤ p.extraSlots ∧ ∀ j : Tariff p, d.boundary j.castSucc<d.boundary j.succ
  feasible := fun d => execute d p.days d.initial
  observe := fun _ a => a
  value := fun d => values d d.initial
  sense := .min
theorem renewalAtZero {p : Parameter} {d : Input p} {h : Strategic p} {u : U p} :
    u ∈ eligibleSet d h ↔ (h (d.component u)).map Fin.val=some 0 := by simp [eligibleSet]

end
end RenewalMaintenance



namespace WholeReference
abbrev Parameter := RenewalMaintenance.Parameter
abbrev Input (p : Parameter) := RenewalMaintenance.Input p
abbrev Plan (p : Parameter) := RenewalMaintenance.Plan p
abbrev Value (_ : Parameter) := RenewalMaintenance.Value
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) := RenewalMaintenance.model p
end WholeReference

namespace General
open RenewalMaintenance Classical
noncomputable section
open scoped BigOperators
structure Spec where
  grid : RenewalMaintenance.Parameter
  actions : Nat
  scenarios : Nat
  history : Nat
  quota : C grid → Fin actions → Nat
abbrev Act (q : Spec) := Fin q.actions
abbrev Scene (q : Spec) := Fin q.scenarios
abbrev State (q : Spec) := ℝ × (Fin q.history → ℝ)
abbrev Strategy (q : Spec) := (c : C q.grid) → (a : Act q) → Fin (q.quota c a) → ℝ
structure Data (q : Spec) where
  stepSize : ℝ
  earliest : ℝ
  separation : ℝ
  probability : Scene q → ℝ
  reset : Act q
  decode : Finset (Act q) → Option (Act q)
  roundStep : ℝ → ℤ
  owner : U q.grid → C q.grid
  initial : Severity q.grid
  aggregate : Severity q.grid → C q.grid → State q
  natural : C q.grid → Scene q → Nat → ℝ → State q
  intervene : C q.grid → Scene q → Nat → Act q → State q → State q
  renew : C q.grid → Scene q → Nat → State q
  resource : Scene q → Strategy q → (Nat → C q.grid → State q) → Prop
  eta : ℝ
  limit : C q.grid → ℝ
  reference : C q.grid → ℝ
  penalty : C q.grid → Act q → ℝ
  scale : ℝ
  work : Act q → RenewalMaintenance.Input q.grid
  eligible : Act q → Severity q.grid → Finset (C q.grid) → Finset (U q.grid)
  hours : Act q → Severity q.grid → Finset (U q.grid) → ℝ
  observed : Nat → Option (Severity q.grid)
  simulate : Nat → Severity q.grid → (Act q → Finset (U q.grid)) → Severity q.grid
structure Stage (q : Spec) where
  schedule : Strategy q
  trials : Act q → List (Trial q.grid)
  treated : Act q → Finset (U q.grid)
abbrev Outcome (q : Spec) := ℝ × (Act q → List (ℝ × List ℝ))
variable {q : Spec}
def legalData (d : Data q) :=
  0 < d.stepSize ∧ 0 < d.separation ∧ q.grid.control ≤ q.grid.prediction ∧
  (∀ h, 0 ≤ d.probability h) ∧ (∑ h, d.probability h) = 1 ∧
  0 ≤ d.eta ∧ d.eta ≤ 1 ∧
  (∀ z (m : ℤ), |(d.roundStep z : ℝ)-z| ≤ |(m : ℝ)-z|) ∧
  d.decode ∅ = none ∧ (∀ s, s.Nonempty → ∃ a ∈ s, d.decode s = some a) ∧
  (∀ a u, (d.work a).component u = d.owner u) ∧
  q.grid.extraTariffs ≤ q.grid.extraSlots ∧
  ∀ a, let cfg := d.work a
       cfg.trackMin < cfg.trackMax ∧ 0 < cfg.onSpeed ∧ 0 < cfg.offSpeed ∧
       0 < cfg.minLength ∧ cfg.minLength ≤ cfg.maxLength ∧ 0 < cfg.minSlot ∧
       (∀ j : Tariff q.grid, cfg.boundary j.castSucc < cfg.boundary j.succ) ∧
       (∀ u, cfg.trackMin ≤ cfg.position u ∧ cfg.position u ≤ cfg.trackMax)
def active (d : Data q) (s : Strategy q) (c : C q.grid) (n : Nat) :=
  d.decode (Finset.univ.filter fun a => n < q.grid.control ∧
    ∃ j, d.roundStep (s c a j/d.stepSize) = (n:ℤ))
def path (d : Data q) (w : Severity q.grid) (s : Strategy q) (h : Scene q) : Nat → C q.grid → State q
  | 0 => d.aggregate w
  | n+1 => fun c =>
    match active d s c n with
    | none => d.natural c h n (path d w s h n c).1
    | some a => if a = d.reset then d.renew c h n else d.intervene c h n a (path d w s h n c)
def allowed (d : Data q) (w : Severity q.grid) (s : Strategy q) (h : Scene q) :=
  d.resource h s (path d w s h) ∧
  ∀ c (n : Fin q.grid.prediction), (path d w s h (n.val+1) c).1 ≤ d.limit c
def times (d : Data q) (s : Strategy q) :=
  ∀ c a i, d.earliest ≤ s c a i ∧
    s c a i ≤ q.grid.control*d.stepSize + q.quota c a*d.separation ∧
    ∀ j : Fin (q.quota c a), i.val+1=j.val → d.separation ≤ s c a j-s c a i
def feasible (d : Data q) (w : Severity q.grid) (s : Strategy q) :=
  times d s ∧ d.eta ≤ ∑ h, if allowed d w s h then d.probability h else 0
def charge (d : Data q) (w : Severity q.grid) (s : Strategy q) (h : Scene q) :=
  ∑ c, ∑ n : Fin q.grid.prediction, (|(path d w s h (n.val+1) c).1 - d.reference c| +
    (match active d s c n.val with
     | none => 0
     | some a => d.scale * d.penalty c a))
def expectation (d : Data q) (w : Severity q.grid) (s : Strategy q) :=
  ∑ h, d.probability h * charge d w s h
def pending (d : Data q) (s : Strategy q) (a : Act q) :=
  Finset.univ.filter (fun c => active d s c 0 = some a)
def applyDay (d : Data q) (w : Severity q.grid) (x : Stage q) :=
  ∀ a, let jobs := pending d x.schedule a
       let us := d.eligible a w jobs
       if jobs = ∅ then x.trials a = [] ∧ x.treated a = ∅
       else (∀ u ∈ us, d.owner u ∈ jobs) ∧
         iterate (d.work a) w us (d.hours a w us) (x.trials a) (x.treated a)
def next (d : Data q) (w : Severity q.grid) (x : Stage q) (n : Nat) :=
  (d.observed n).getD (d.simulate n w x.treated)
def executeDays (d : Data q) : Nat → Severity q.grid → List (Stage q) → Prop
  | 0,_,ls => ls = []
  | _+1,_,[] => False
  | n+1,w,x::xs =>
    feasible d w x.schedule ∧
    (∀ s, feasible d w s → expectation d w x.schedule ≤ expectation d w s) ∧
    applyDay d w x ∧ executeDays d n (next d w x (q.grid.days-(n+1))) xs
def prices (d : Data q) (w : Severity q.grid) (x : Stage q) (a : Act q) :=
  let cfg := d.work a
  let us := d.eligible a w (pending d x.schedule a)
  (x.trials a).map fun t => (midCost cfg t.slots, (enabled cfg t).map fun s =>
      lowValue cfg w (unserved cfg us t s) (t.clusters s))
def report (d : Data q) : Nat → Severity q.grid → List (Stage q) → List (Outcome q)
  | _,_,[] => []
  | n,w,x::xs => (expectation d w x.schedule, prices d w x)::report d (n+1) (next d w x n) xs
def model (q : Spec) : ModelJudge.Model (Data q) (List (Stage q)) (List (Outcome q)) where
  Raw := fun _ => List (Stage q)
  accepts := legalData
  feasible := fun d => executeDays d q.grid.days d.initial
  observe := fun _ x => x
  value := fun d => report d 0 d.initial
  sense := .min
end
end General
