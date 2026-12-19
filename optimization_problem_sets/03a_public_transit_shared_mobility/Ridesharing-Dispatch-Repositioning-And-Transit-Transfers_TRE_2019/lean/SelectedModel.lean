import ModelJudge
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
namespace TransitReplay
noncomputable section
open Classical
open scoped BigOperators
abbrev Zone := Bool
structure Place where
  pos : ℝ
  zone : Zone
structure Rail where
  origin : Nat
  dest : Nat
  phase : ℝ
  headway : ℝ
  transit : ℝ
structure Request where
  root : Nat
  origin : Place
  dest : Place
  time : ℝ
inductive Mode | direct | preWalk | postWalk | both deriving DecidableEq
structure Leg where
  request : Request
  mode : Mode
  rail : Option Rail
  origin : Place
  dest : Place
  ready : ℝ
  id : Nat
  boarded : Option ℝ
structure Stop where
  id : Nat
  pick : Bool
structure Car where
  id : Nat
  x : ℝ
  legs : List Leg
  route : List Stop
  moving : Option ℝ
structure Visit where
  id : Nat
  pick : Bool
  time : ℝ
  place : Place
  vehicle : Nat
structure Bin where
  period : Int
  zone : Zone
  arrivals : List ℝ
  rides : List ℝ
structure Parameter where
  slots : Zone → Nat
structure Input (p : Parameter) where
  stations : List Nat
  location : Nat → Place
  trains : List Rail
  cars : List (Nat × Place)
  requests : List Request
  history : List Bin
  right : ℝ
  left : ℝ
  walk : ℝ
  seats : Nat
  k : Nat
  radius : ℝ
  gamma : ℝ
  beta : ℝ
  gap : ℝ
  warmup : ℝ
  home : Zone → ℝ
  zoneRight : ℝ
  zoneLeft : ℝ
  flowCost : Zone → Zone → ℝ
  theta : ℝ
  waiting : Nat
  reliability : ℝ
  intensity : (z : Zone) → Fin (p.slots z) → ℝ
  valid : 0 < right ∧ 0 < left ∧ 0 < walk ∧ 0 < seats ∧ 0 < k ∧ 0 < gap ∧
    0 < reliability ∧ reliability < 1 ∧ ∀ r ∈ trains, 0 < r.headway ∧ 0 ≤ r.transit
  distinct : stations.Nodup ∧ (cars.map Prod.fst).Nodup ∧ (requests.map Request.root).Nodup ∧
    (trains.map (fun r => (r.origin,r.dest))).Nodup
  operating : 0 ≤ radius ∧ 0 ≤ gamma ∧ gamma ≤ 1 ∧ 0 ≤ beta ∧ 0 ≤ theta ∧ 0 ≤ warmup ∧
    0 < zoneRight ∧ 0 < zoneLeft ∧ (∀ i j, 0 ≤ flowCost i j) ∧ (∀ q ∈ requests, 0 ≤ q.time)
  roots : ∀ z m, let n := m.val+1
    let x := intensity z m
    0 < x ∧ (∑ k ∈ Finset.range n, (((n-k)*n.factorial*n^waiting : Nat):ℝ) /
      (k.factorial : ℝ) / x^(n+waiting+1-k)) = 1/(1-reliability)
def road {p} (d : Input p) (a b : ℝ) := abs (a-b) *(if a ≤ b then d.right else d.left)
def cost {p} (d : Input p) (t journey : ℝ) := d.gamma*t+(1-d.gamma)*(d.beta*t^2+journey)
def arrival (r : Rail) (t : ℝ) := r.phase + (max 0 (⌈(t-r.phase)/r.headway⌉ : Int) : ℝ)*r.headway+r.transit
def lexlt : List ℝ → List ℝ → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | x::xs,y::ys => if x=y then lexlt xs ys else decide (x<y)
def best {α : Type} (key : α → List ℝ) (xs : List α) : Option α :=
  xs.foldl (fun old v => match old with
    | none => some v
    | some a => if lexlt (key v) (key a) then some v else some a) none
def sorted {α : Type} (key : α → List ℝ) (xs : List α) := xs.mergeSort (fun a b => !(lexlt (key b) (key a)))
structure RouteResult where
  t : ℝ
  x : ℝ
  occupants : List Nat
  journey : ℝ
  visits : List Visit
def evaluate {p} (d : Input p) (now : ℝ) (v : Car) (legs : List Leg) (route : List Stop) (partialOK : Bool) : Option RouteResult := do
  let initial : RouteResult := ⟨now,v.x,(legs.filter (fun l => l.boarded.isSome)).map Leg.id,0,[]⟩
  let s ← route.foldlM (fun (s : RouteResult) st => do
    let l ← legs.find? (fun q => q.id == st.id)
    let a := if st.pick then l.origin else l.dest
    let reach := s.t + road d s.x a.pos
    let t := if st.pick then max l.ready reach else reach
    let entry : Visit := ⟨l.id,st.pick,t,a,v.id⟩
    if st.pick then
      if s.occupants.contains l.id || decide (d.seats ≤ s.occupants.length) then none
      else some ⟨t,a.pos,l.id::s.occupants,s.journey,s.visits++[entry]⟩
    else if s.occupants.contains l.id then
      some ⟨t,a.pos,s.occupants.erase l.id,s.journey+t-l.ready,s.visits++[entry]⟩
    else if partialOK then some {s with t:=t,x:=a.pos} else none) initial
  if s.occupants.isEmpty then some s else none
def sequenceKey (r : List Stop) : List ℝ := r.bind (fun s => [(s.id : ℝ),if s.pick then 1 else 0])
def rankRoute {p} (d : Input p) (now : ℝ) (s : RouteResult) (r : List Stop) : List ℝ :=
  [s.t-now,cost d (s.t-now) s.journey] ++ sequenceKey r
def candidates {p} (d : Input p) (t : ℝ) (v : Car) (legs : List Leg) (routes : List (List Stop)) (partialOK : Bool) :=
  routes.filterMap (fun r => (evaluate d t v legs r partialOK).map (fun s => (r,s)))
def improve {p} (d : Input p) (t : ℝ) (v : Car) (legs : List Leg) (fuel : Nat) (r : List Stop) : List Stop :=
  match fuel with
  | 0 => r
  | n+1 =>
    let variants := (List.range r.length).bind (fun i => (List.range (r.length-i-1)).map (fun span =>
      r.take i ++ ((r.drop i).take (span+2)).reverse ++ r.drop (i+span+2)))
    match evaluate d t v legs r false,
      best (fun q => (rankRoute d t q.2 q.1).take 2) (candidates d t v legs variants false) with
    | some old,some (r',s) => if lexlt ((rankRoute d t s r').take 2) ((rankRoute d t old r).take 2)
      then improve d t v legs n r' else r
    | _,_ => r
def inserted {p} (d : Input p) (t : ℝ) (v : Car) (legs : List Leg) : Option (List Stop × RouteResult) := do
  let left := sorted (fun (l : Leg) => [-l.dest.pos,l.id]) (legs.filter (fun l => decide (l.dest.pos < v.x)))
  let right := sorted (fun (l : Leg) => [l.dest.pos,l.id]) (legs.filter (fun l => decide (v.x ≤ l.dest.pos)))
  let dropOnly := [left++right,right++left].map (fun ord => ord.map (fun l => (⟨l.id,false⟩ : Stop)))
  let base ← best (fun q => [q.2.t-t]++sequenceKey q.1) (candidates d t v legs dropOnly true)
  let jobs := sorted (fun (l : Leg) => [l.ready,l.id]) (legs.filter (fun l => l.boarded.isNone))
  let r ← jobs.foldlM (fun r l => do
    let before := r.takeWhile (fun b => b.id != l.id || b.pick)
    let choices := (List.range (before.length+1)).map (fun pos => r.take pos ++ [⟨l.id,true⟩] ++ r.drop pos)
    let chosen ← best (fun q => rankRoute d t q.2 q.1) (candidates d t v legs choices true)
    pure chosen.1) base.1
  let final := improve d t v legs (Nat.factorial r.length + 1) r
  let s ← evaluate d t v legs final false
  pure (final,s)
structure Ride where
  vehicle : Nat
  route : List Stop
  delta : ℝ
  finish : ℝ
  origin : Place
  dest : Place
  ready : ℝ
def polarity (negative : Bool) (x : ℝ) := if negative then -x else x
def ride {p} (d : Input p) (negative : Bool) (now : ℝ) (cars : List Car) (req : Request)
    (id : Nat) (o dest : Place) (ready : ℝ) : Option Ride :=
  best (fun a => [polarity negative a.delta,a.finish,a.vehicle]) (cars.filterMap (fun v => do
    if road d v.x o.pos > d.radius then none else
    let old ← evaluate d now v v.legs v.route false
    let oldCost := match v.moving with
      | some target => cost d (road d v.x target) 0
      | none => cost d (old.t-now) old.journey
    let newLeg : Leg := ⟨req,.direct,none,o,dest,ready,id,none⟩
    let (r,s) ← inserted d now v (v.legs++[newLeg])
    let stop ← s.visits.find? (fun a => a.id == id && !a.pick)
    some ⟨v.id,r,cost d (s.t-now) s.journey-oldCost,stop.time,o,dest,ready⟩))
structure Choice where
  mode : Mode
  rail : Option Rail
  committed : Ride
  score : ℝ
  finish : ℝ
def modeRank : Mode → ℝ | .direct => 0 | .both => 1 | .postWalk => 2 | .preWalk => 3
def dispatch {p} (d : Input p) (neg : Bool) (now : ℝ) (cars : List Car) (req : Request)
    (id : Nat) (exitOnly : Bool) : Option Choice := Id.run do
  let o := req.origin
  let dest := req.dest
  let direct := (ride d neg now cars req id o dest now).map (fun a => (⟨.direct,none,a,polarity neg a.delta,a.finish⟩ : Choice))
  let entries := (sorted (fun i => [road d o.pos (d.location i).pos,i]) d.stations).take d.k
  let exits := (sorted (fun i => [road d (d.location i).pos dest.pos,i]) d.stations).take d.k
  let eligible := d.trains.filter (fun r => entries.contains r.origin && exits.contains r.dest)
  let multi := if exitOnly then [] else eligible.bind (fun r =>
    let a := d.location r.origin
    let b := d.location r.dest
    let pre := ride d neg now cars req id o a now
    let post := ride d neg now cars req id b dest now
    let walkIn := d.walk * road d o.pos a.pos
    let walkOut := d.walk * road d b.pos dest.pos
    let railCost := r.headway/2 + r.transit
    let rw := pre.map (fun x => (⟨.postWalk,some r,x,railCost+walkOut+polarity neg x.delta,arrival r x.finish+walkOut⟩ : Choice))
    let wr := post.bind (fun _ => (ride d neg now cars req id b dest (arrival r (now+walkIn))).map (fun x =>
      (⟨.preWalk,some r,x,railCost+walkIn+polarity neg x.delta,x.finish⟩ : Choice)))
    let rr := pre.bind (fun x => post.map (fun y => (⟨.both,some r,x,railCost+polarity neg (x.delta+y.delta),
      arrival r x.finish+y.finish-now⟩ : Choice)))
    [rw,wr,rr].filterMap (fun x => x))
  let options := direct.toList++multi
  let menu := [Mode.direct,.postWalk,.preWalk,.both].filterMap (fun m =>
    best (fun c => [c.finish,c.score]++(c.rail.toList.bind (fun r => [(r.origin:ℝ),r.dest])))
      (options.filter (fun c => decide (c.mode=m))))
  return best (fun c => [c.score,c.finish,modeRank c.mode]) menu
structure Reposition (p : Parameter) where
  assign : Zone → Zone
  flow : Zone → Zone → Nat
  use : (z : Zone) → Fin (p.slots z) → ℝ
structure Epoch where
  rate : Zone → ℝ
  service : Zone → ℝ
  center : Zone → ℝ
  idle : Zone → List Nat
def legal {p} (d : Input p) (positive : Bool) (e : Epoch) (a : Reposition p) : Prop :=
  (∀ i j, positive = true → 0 < a.flow i j) ∧
  (∀ j m, 0 ≤ a.use j m ∧ a.use j m ≤ 1) ∧
  (∀ j (k m : Fin (p.slots j)), k.val+1=m.val → a.use j m ≤ a.use j k) ∧
  (∀ i, ∃ m : Fin (p.slots (a.assign i)), m.val=0 ∧ a.use (a.assign i) m=1) ∧
  (∀ j, (∑ i : Zone, if a.assign i=j then e.rate i else 0) ≤ e.service j *
    (∑ m : Fin (p.slots j), a.use j m * (d.intensity j m -
      (if 0 < m.val then d.intensity j ⟨m.val-1,lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else 0)))) ∧
  (∑ j : Zone, ∑ m, a.use j m) = ∑ j : Zone, ((e.idle j).length : ℝ) ∧
  (∀ j, (∑ k : Zone, a.flow j k) ≤ (e.idle j).length) ∧
  ∀ j, (∑ m, a.use j m) + (∑ k : Zone, (a.flow j k : ℝ)) ≤
    (e.idle j).length + (∑ k : Zone, (a.flow k j : ℝ))
def transferCost {p} (d : Input p) (e : Epoch) (a : Reposition p) : ℝ :=
  (∑ i : Zone, e.rate i * abs (e.center i-e.center (a.assign i)) *
    (if e.center i ≤ e.center (a.assign i) then d.zoneRight else d.zoneLeft)) +
  d.theta * ∑ i : Zone, ∑ j : Zone, d.flowCost i j*(a.flow i j : ℝ)
def optimal {p} (d : Input p) (positive : Bool) (e : Epoch) (a : Reposition p) : Prop :=
  legal d positive e a ∧ ∀ a', legal d positive e a' → transferCost d e a ≤ transferCost d e a'
inductive EventKind | enter (req : Request) | exit (req : Request) | walkFinish (id : Nat)
structure Event where
  t : ℝ
  kind : EventKind
inductive Exception | unavailable (id : Nat) | undefinedRates | noRelocation
structure World (p : Parameter) where
  now : ℝ
  epoch : Nat
  cars : List Car
  queue : List Event
  stats : List Bin
  choices : List (ℝ × Nat × Choice)
  visits : List Visit
  completions : List (Nat × ℝ)
  railLog : List (Nat × Rail × ℝ × ℝ)
  relocations : List (ℝ × Epoch × Option (Reposition p))
  halt : Option Exception
def initial {p} (d : Input p) : World p :=
  ⟨0,0,d.cars.map (fun c => ⟨c.1,c.2.pos,[],[],none⟩),
    d.requests.map (fun r => ⟨r.time,.enter r⟩),d.history,[],[],[],[],[],none⟩
def zoneOf {p} (d : Input p) (x : ℝ) : Zone := decide (abs (x - d.home true) < abs (x - d.home false))
def headStop (v : Car) : Option (Stop × Leg) := do
  let st ← v.route.head?
  let leg ← v.legs.find? (fun l => l.id == st.id)
  pure (st,leg)
def target (v : Car) : Option (ℝ × Option ℝ) := match headStop v with
  | some (s,l) => if s.pick then some (l.origin.pos,some l.ready) else some (l.dest.pos,none)
  | none => v.moving.map (fun x => (x,none))
def due {p} (d : Input p) (w : World p) (v : Car) : Option ℝ :=
  (target v).map (fun loc => let t := w.now + road d v.x loc.1
    max t (loc.2.getD t))
def moveTo {p} (d : Input p) (w : World p) (time : ℝ) : World p :=
  {w with now:=time, cars:=w.cars.map (fun v => match target v with
    | none => v
    | some (x,_) => {v with x := if road d v.x x ≤ time-w.now then x else
      if v.x < x then v.x + (time-w.now)/d.right else v.x - (time-w.now)/d.left})}
def replaceCar (cars : List Car) (v : Car) := cars.map (fun c => if c.id=v.id then v else c)
def railEvent {p} (d : Input p) (w : World p) (l : Leg) (r : Rail) (ready : ℝ) : World p :=
  let t := arrival r ready
  let exitPlace := d.location r.dest
  let q := match l.mode with
    | .postWalk => w.queue ++ [⟨t+d.walk*road d exitPlace.pos l.request.dest.pos,.walkFinish l.request.root⟩]
    | .both => w.queue ++ [⟨t,.exit ⟨l.request.root,exitPlace,l.request.dest,t⟩⟩]
    | _ => w.queue
  {w with queue := q, railLog:=w.railLog++[(l.request.root,r,t-r.transit,t)]}
def physical {p} (d : Input p) (w : World p) (v : Car) : World p :=
  match headStop v with
  | none => {w with cars:=replaceCar w.cars {v with moving:=none}}
  | some (s,l) =>
    let a := if s.pick then l.origin else l.dest
    let recd : Visit := ⟨l.id,s.pick,w.now,a,v.id⟩
    let legs := if s.pick then v.legs.map (fun j => if j.id=l.id then {j with boarded:=some w.now} else j)
      else v.legs.filter (fun j => j.id != l.id)
    let w' := {w with cars:=replaceCar w.cars {v with route:=v.route.drop 1,legs:=legs},
                       visits:=w.visits++[recd]}
    if s.pick then w' else
      let record : Bin := ⟨⌊w.now/d.gap⌋,l.origin.zone,[],[w.now-(l.boarded.getD w.now)]⟩
      let w'' := {w' with stats:=w'.stats++[record]}
      match l.mode,l.rail with
      | .both,some r | .postWalk,some r => railEvent d w'' l r w.now
      | _,_ => {w'' with completions:=w''.completions++[(l.request.root,w.now)]}
def assignRequest {p} (d : Input p) (neg : Bool) (w : World p) (q : Request) (exitOnly : Bool) : World p :=
  let j := 2*q.root + if exitOnly then 1 else 0
  match dispatch d neg w.now w.cars q j exitOnly with
  | none => {w with halt:=some (.unavailable j)}
  | some c =>
    let a := c.committed
    let l : Leg := ⟨q,c.mode,c.rail,a.origin,a.dest,a.ready,j,none⟩
    let cars := w.cars.map (fun v => if v.id=a.vehicle then
      {v with legs:=v.legs++[l],route:=a.route,moving:=none} else v)
    let stats : Bin := ⟨⌊w.now/d.gap⌋,q.origin.zone,[q.origin.pos],[]⟩
    let w' := {w with cars:=cars,choices:=w.choices++[(w.now,j,c)], stats:=w.stats++[stats]}
    match c.mode,c.rail with
    | .preWalk,some r => railEvent d w' l r (w.now+d.walk*road d q.origin.pos (d.location r.origin).pos)
    | _,_ => w'
def anticipated {p} (d : Input p) (w : World p) : List (ℝ × Zone) :=
  let actual := w.queue.filterMap (fun e => match e.kind with
    | .exit r => some (e.t,r.origin.zone)
    | _ => none)
  let future := w.cars.bind (fun v => match evaluate d w.now v v.legs v.route false with
    | none => []
    | some s => v.legs.filterMap (fun l => do
      if l.mode != .both then none else
      let r ← l.rail
      let drop ← s.visits.find? (fun x => x.id==l.id && !x.pick)
      some (arrival r drop.time,(d.location r.dest).zone)))
  actual++future
def bins {p} (d : Input p) (w : World p) (z : Zone) (k : Fin 3) :=
  let period := ⌊w.now/d.gap⌋-(k.val:ℤ)-1
  let rows := w.stats.filter (fun b => decide (b.period=period ∧ b.zone=z))
  (rows.bind Bin.arrivals,rows.bind Bin.rides)
def definedRates {p} (d : Input p) (w : World p) : Prop := ∀ z k,
  (bins d w z k).1 ≠ [] ∧ (bins d w z k).2 ≠ [] ∧ (bins d w z k).2.sum ≠ 0
def estimate {p} (d : Input p) (w : World p) : Epoch where
  rate := fun z => (∑ k : Fin 3, ((bins d w z k).1.length : ℝ)/d.gap)/3 +
    (((anticipated d w).filter (fun e => decide
      (e.2=z ∧ w.now ≤ e.1 ∧ e.1 < ((⌊w.now/d.gap⌋ : ℤ)+1 : ℝ)*d.gap))).length : ℝ)/d.gap
  service := fun z => (∑ k : Fin 3, ((bins d w z k).2.length : ℝ)/(bins d w z k).2.sum)/3
  center := fun z => (∑ k : Fin 3, (bins d w z k).1.sum/(bins d w z k).1.length)/3
  idle := fun z => ((w.cars.filter (fun v => v.route.isEmpty && v.moving.isNone && decide (zoneOf d v.x=z))).map Car.id).mergeSort (· ≤ ·)
def applyRelocation {p} (w : World p) (e : Epoch) (a : Reposition p) : World p :=
  let cars := w.cars.map (fun v =>
    if ((e.idle false).take (a.flow false true)).contains v.id then {v with moving:=some (e.center true)}
    else if ((e.idle true).take (a.flow true false)).contains v.id then {v with moving:=some (e.center false)}
    else v)
  {w with cars:=cars,epoch:=w.epoch+1,relocations:=w.relocations++[(w.now,e,some a)]}
def relocate {p} (d : Input p) (pos : Bool) (w next : World p) : Prop :=
  if w.halt.isSome || decide (w.now ≤ max ((w.epoch:ℝ)*d.gap) d.warmup) then next=w
  else if definedRates d w then
    let e := estimate d w
    (∃ a, optimal d pos e a ∧ next=applyRelocation w e a) ∨
    ((∀ a, ¬ legal d pos e a) ∧ next={w with epoch:=w.epoch+1,halt:=some .noRelocation,relocations:=w.relocations++[(w.now,e,none)]})
  else next={w with halt:=some .undefinedRates}
inductive Pending | car (index : Nat) | queued (index : Nat)
def nextEvent {p} (d : Input p) (w : World p) : Option (ℝ × Pending) :=
  let vehicle := w.cars.enum.filterMap (fun v => (due d w v.2).map (fun t => (t,Pending.car v.1)))
  let queued := w.queue.enum.map (fun e => (e.2.t,Pending.queued e.1))
  best (fun a => [a.1]) (vehicle++queued)
def step {p} (d : Input p) (negative positive : Bool) (w next : World p) : Prop :=
  w.halt.isNone ∧ match nextEvent d w with
    | none => False
    | some (time,which) =>
      let w' := moveTo d w time
      match which with
      | .car i => ∃ v, w'.cars.get? i=some v ∧ next=physical d w' v
      | .queued i => ∃ e, w'.queue.get? i=some e ∧
        let w'' := {w' with queue:=w'.queue.take i ++ w'.queue.drop (i+1)}
        match e.kind with
        | .walkFinish j => next={w'' with completions:=w''.completions++[(j,time)]}
        | .enter r => relocate d positive (assignRequest d negative w'' r false) next
        | .exit r => relocate d positive (assignRequest d negative w'' r true) next
def ends {p} (d : Input p) (w : World p) : Prop := w.halt.isSome ∨ nextEvent d w = none
def complete {p} (d : Input p) (negative positive : Bool) (w : World p) : List (World p) → Prop
  | [] => ends d w
  | v::vs => step d negative positive w v ∧ complete d negative positive v vs
abbrev Plan (p : Parameter) := Bool → Bool → List (World p)
/-- Dispatch and relocation optimize at their respective events. The replay has no scalar global objective. -/
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) Unit where
  Raw := fun _ => Plan p
  accepts := fun _ => True
  feasible := fun d x => ∀ negative positive, complete d negative positive (initial d) (x negative positive)
  observe := fun _ x => x
  value := fun _ _ => ()
  sense := .min
end
end TransitReplay
