import ModelJudge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
structure Parameter where
  nodes : Nat
  roads : Nat
  agents : Nat
  seconds : Nat
  episodes : Nat
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Edge (p : Parameter) := Fin p.roads
abbrev Agent (p : Parameter) := Fin p.agents
abbrev Episode (p : Parameter) := Fin p.episodes
abbrev RoadList (p : Parameter) := List (Edge p)
structure Input (p : Parameter) where
  src : Edge p → Node p
  dst : Edge p → Node p
  length : Edge p → ℝ
  lanes : Edge p → Nat
  travel : Edge p → Nat
  capacity : Edge p → Nat
  green : Edge p → Fin 4
  group : Node p → Agent p
  position : Node p → ℝ × ℝ
  neighbors : Nat
  controlInterval : Nat
  minGreen : Nat
  maxGreen : Nat
  periodic : Nat
  yellow : Nat
  red : Nat
  baseRate : ℝ
  multiplier : Node p → ℝ
  route : Node p → Node p → RoadList p
  journeys : Episode p → Fin p.seconds → List (RoadList p)
  draws : Episode p → Fin p.seconds → Agent p → ℝ

structure Observation (p : Parameter) where
  totalClass : Nat
  first : Option (Node p)
  firstClass : Nat
  second : Option (Node p)
  secondClass : Nat
  last : Bool
abbrev Joint (p : Parameter) := List (Observation p)
abbrev Policy (p : Parameter) := Agent p → List Bool → Joint p → ℝ → Bool
abbrev Plan := Policy
abbrev Value (_ : Parameter) := ℝ
structure Signal where
  phase : Fin 4
  start : Nat
  pending : Option (Nat × Fin 4)
  desired : Fin 4
structure Moving (p : Parameter) where
  dest : Edge p
  due : Nat
  remaining : RoadList p
structure State (p : Parameter) where
  queue : Edge p → List (RoadList p)
  outside : Edge p → List (RoadList p)
  traffic : List (Moving p)
  lights : Node p → Signal
  actions : Agent p → List Bool
  created : Nat
  finished : Nat
  sampled : Nat
variable {p : Parameter}
def init (p : Parameter) : State p :=
  ⟨fun _ => [],fun _ => [],[],fun v => ⟨⟨v.val%4,Nat.mod_lt _ (by decide)⟩,0,none,
    ⟨v.val%4,Nat.mod_lt _ (by decide)⟩⟩,fun _ => [],0,0,0⟩

def lengthOf (d : Input p) (es : RoadList p) : ℝ := (es.map d.length).foldl (·+·) 0
def links (d : Input p) (u v : Node p) : RoadList p → Prop
  | [] => u = v
  | e::r => d.src e = u ∧ links d (d.dst e) v r
def shortest (d : Input p) (r : RoadList p) : Prop :=
  ∃ u v, u ≠ v ∧ links d u v r ∧ ∀ s, links d u v s → lengthOf d r ≤ lengthOf d s
def shape (p : Parameter) (o : Node p) (t : Nat) : ℝ :=
  1+0.23*Real.sin (2*Real.pi*t/p.seconds+0.27*o.val)+0.13*Real.sin (4*Real.pi*t/p.seconds+0.6)
def poissonMean (d : Input p) (o : Node p) (t : Nat) : ℝ :=
  d.baseRate*d.multiplier o*shape p o t / ((∑ u : Fin p.seconds, shape p o u.val)/p.seconds)
-- The recorded destinations have independent uniform marks among the other
-- nodes. Counts at each origin and each second have their own Poisson mass.
def demandMass (d : Input p) (ep : Episode p) (t : Fin p.seconds) : ℝ :=
  ∏ o : Node p, (let n := ((d.journeys ep t).filter (fun r =>
                   decide (r.head?.map d.src = some o))).length
                 let m := poissonMean d o t.val
                 m^n*Real.exp (-m)/(n.factorial : ℝ) * (1/((p.nodes-1 : Nat) : ℝ))^n)
def region (d : Input p) (a : Agent p) := (List.finRange p.nodes).filter (fun v => decide (d.group v=a))
def center (d : Input p) (a : Agent p) : ℝ × ℝ :=
  let vs := region d a
  ((vs.map (fun v => (d.position v).1)).foldl (·+·) 0 / vs.length,
   (vs.map (fun v => (d.position v).2)).foldl (·+·) 0 / vs.length)
def dist (d : Input p) (a b : Agent p) : ℝ := ((center d a).1-(center d b).1)^2+((center d a).2-(center d b).2)^2
def neighbors (d : Input p) (a : Agent p) : List (Agent p) := by
  classical exact (((List.finRange p.agents).filter (fun b => decide (b≠a))).mergeSort
    (fun b c => decide (dist d a b < dist d a c ∨ (dist d a b=dist d a c ∧ b.val ≤ c.val)))).take d.neighbors
def inbound (d : Input p) (v : Node p) := (List.finRange p.roads).filter (fun e => decide (d.dst e=v))
def occupied (s : State p) (e : Edge p) :=
  (s.queue e).length + (s.traffic.filter (fun m => decide (m.dest=e))).length
def qn (d : Input p) (s : State p) (v : Node p) := ((inbound d v).map (fun e => (s.queue e).length)).foldl Nat.add 0
def level (n : Nat) := if n≤5 then 0 else if n≤10 then 1 else 2
def latest (s : State p) (a : Agent p) : Bool := ((s.actions a).head?).getD false
def observation (d : Input p) (s : State p) (a : Agent p) : Observation p :=
  let vs := region d a
  let ranked := vs.mergeSort (fun i j => decide (qn d s j < qn d s i ∨ (qn d s j=qn d s i ∧ i.val ≤ j.val)))
  let cls := fun (v : Option (Node p)) => level ((v.map (qn d s)).getD 0)
  ⟨level ((vs.map (qn d s)).foldl Nat.add 0),ranked.head?,cls ranked.head?,ranked.tail.head?,cls ranked.tail.head?,latest s a⟩
def density (d : Input p) (s : State p) (e : Edge p) := (occupied s e : ℝ)/(d.length e*d.lanes e)
def best (d : Input p) (s : State p) (es : RoadList p) : Option (Edge p) := by
  classical exact (es.mergeSort (fun i j => decide (density d s j < density d s i ∨
    (density d s j=density d s i ∧ i.val ≤ j.val)))).head?
def choose (d : Input p) (s : State p) (x : Policy p) (e : Episode p) (t : Fin p.seconds) : State p :=
  let act := fun a => x a ((s.actions a).reverse) ((a :: neighbors d a).map (observation d s)) (d.draws e t a)
  {s with actions := fun a => act a :: s.actions a, lights := fun v =>
    let light := s.lights v
    if act (d.group v) then light else
    {light with desired := (((best d s (inbound d v)).map d.green).getD light.phase)}}

def arrive (s : State p) : RoadList p → State p
  | [] => s
  | e::r => {s with created := s.created+1,outside := Function.update s.outside e ((s.outside e)++[r])}
def admit (d : Input p) (t : Nat) (s : State p) (e : Edge p) : State p :=
  let room := d.capacity e - occupied s e
  let waiting := s.outside e
  let newCars := (waiting.take room).map (fun r => (⟨e,t+d.travel e,r⟩ : Moving p))
  {s with traffic := s.traffic++newCars, outside := Function.update s.outside e (waiting.drop room)}
def finishTravel (t : Nat) (s : State p) : State p :=
  let due := s.traffic.filter (fun m => decide (m.due=t))
  let others := s.traffic.filter (fun m => decide (m.due≠t))
  due.foldl (fun a m => {a with queue := Function.update a.queue m.dest ((a.queue m.dest)++[m.remaining])}) {s with traffic := others}

def updateLight (d : Input p) (s : State p) (t : Nat) (v : Node p) : Signal :=
  let l := s.lights v
  let l := match l.pending with
    | some (ready,phase) => if ready≤t then {l with phase:=phase,start:=t,pending:=none} else l
    | none => l
  if l.pending.isSome then l else
  let age := t-l.start
  let target := if d.maxGreen≤age then
      (((best d s ((inbound d v).filter (fun i => decide (d.green i≠l.phase)))).map d.green).getD l.phase)
    else if d.minGreen≤age then
      if latest s (d.group v) then
        if d.periodic≤age then ⟨(l.phase.val+1)%4,Nat.mod_lt _ (by decide)⟩ else l.phase
      else l.desired
    else l.phase
  if target=l.phase then l else {l with pending:=some (t+d.yellow+d.red,target)}
def release (d : Input p) (t : Nat) (e : Edge p) (s : State p) : State p :=
  match s.queue e with
  | [] => s
  | []::waiting => {s with queue := Function.update s.queue e waiting,finished := s.finished+1}
  | (next::tail)::waiting =>
    if occupied s next < d.capacity next then
      {s with queue := Function.update s.queue e waiting,traffic := s.traffic++[⟨next,t+d.travel next,tail⟩]} else s
def discharge (d : Input p) (t : Nat) (s : State p) (v : Node p) : State p :=
  let l := s.lights v
  if l.pending.isSome || t%2 != 0 then s else
  (inbound d v).foldl (fun a e =>
    if d.green e=l.phase then (List.range (d.lanes e)).foldl (fun b _ => release d t e b) a else a) s
def tick (d : Input p) (x : Policy p) (ep : Episode p) (s : State p) (t : Fin p.seconds) : State p :=
  let s := if t.val % d.controlInterval = 0 then choose d s x ep t else s
  let s := (d.journeys ep t).foldl arrive s
  let s := (List.finRange p.roads).foldl (admit d t.val) s
  let s := finishTravel t.val s
  let s := {s with lights := updateLight d s t.val}
  let s := (List.finRange p.nodes).foldl (fun a j =>
    discharge d t.val a ⟨(t.val+j.val)%p.nodes,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) s
  if (t.val+1)%d.controlInterval=0 then
    {s with sampled:=s.sampled+∑ e, (s.queue e).length} else s
def run (d : Input p) (x : Policy p) (ep : Episode p) := (List.finRange p.seconds).foldl (tick d x ep) (init p)

def valid (d : Input p) : Prop :=
  1<p.nodes ∧ 0<p.agents ∧ 0<p.seconds ∧ 0<p.episodes ∧ 0<d.controlInterval ∧
  p.seconds%d.controlInterval=0 ∧ d.minGreen≤d.maxGreen ∧ 0<d.maxGreen ∧
  (∀ a, 2≤(region d a).length) ∧
  (∀ v : Node p, ∀ ph : Fin 4, ∃ e, d.dst e=v ∧ d.green e≠ph) ∧
  (∀ e, 0<d.length e ∧ 0<d.lanes e ∧ 0<d.travel e ∧ 0<d.capacity e) ∧
  0<d.baseRate ∧ (∀ v, 0<d.multiplier v) ∧
  (∀ u v, u ≠ v → links d u v (d.route u v) ∧ shortest d (d.route u v)) ∧
  (∀ ep t r, r ∈ d.journeys ep t → ∃ u v, u ≠ v ∧ r = d.route u v) ∧
  (∀ ep t, 0 < demandMass d ep t) ∧
  ∀ ep t a, 0≤d.draws ep t a ∧ d.draws ep t a<1
def invariant (d : Input p) (s : State p) : Prop :=
  (∀ e, occupied s e ≤ d.capacity e) ∧
  s.created = s.finished + (∑ e, occupied s e) + ∑ e, (s.outside e).length
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Policy p
  accepts := valid
  feasible := fun d x => ∀ ep, ∀ n ≤ p.seconds,
    invariant d (((List.finRange p.seconds).take n).foldl (tick d x ep) (init p))
  observe := fun _ x => x
  value := fun d x => (∑ ep, ((run d x ep).sampled : ℝ))/(p.episodes*p.agents*(p.seconds/d.controlInterval) : Nat)
  sense := .min
end
end WholeReference
