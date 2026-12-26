import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
open TransitReplay
open scoped BigOperators
noncomputable section
open Classical
namespace Search495
abbrev p : Parameter := ⟨{0},by simp,fun _ => 1⟩
def o : Place := ⟨0,0⟩
def dest : Place := ⟨1,0⟩
def req : Request := ⟨0,o,dest,3,3⟩
def past : List Bin := [⟨0,0,[0],[1/4]⟩,⟨1,0,[0],[1/4]⟩,⟨2,0,[0],[1/4]⟩]
def idle : Car := ⟨0,0,[],[],none⟩
def d : Input p where
  stations := []
  location := fun _ => o
  trains := []
  cars := [idle]
  requests := [req]
  history := past
  directed := fun x y => |x-y|
  walking := fun x y => |x-y|
  enRoute := fun x y t => x + t/|x-y| * (y-x)
  seats := 1
  k := 1
  radius := 2
  gamma := 1
  beta := 1
  gap := 1
  warmup := 2
  region := fun _ => 0
  serviceTime := fun x y => |x-y|
  geography := by simp [p,req,o,dest]
  metric := by
    refine ⟨fun x y => ⟨abs_nonneg _,abs_nonneg _,abs_nonneg _⟩,fun x => by simp,?_,?_⟩
    · intro x y z
      exact abs_sub_le x y z
    · intro x y h
      simp [div_self h.ne']
  flowCost := fun _ _ => 0
  theta := 1
  waiting := 0
  reliability := 3/4
  intensity := fun _ _ => 1/2
  valid := by norm_num
  distinct := by simp
  operating := by norm_num [req]
  roots := by
    intro z _ m
    have em : m.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ m.isLt)
    norm_num [em,Finset.sum_range_succ,Nat.factorial]
def route : List Stop := [⟨0,true⟩,⟨0,false⟩]
def leg : Leg := ⟨req,.direct,none,o,dest,3,0,none⟩
def car : Car := ⟨0,0,[leg],route,none⟩
def choice : Choice := ⟨.direct,none,⟨0,route,1,4,o,dest,3⟩,1,4⟩
def w : World p := ⟨3,0,[car],[],past++[⟨3,0,[0],[]⟩],[(3,0,choice)],[],[],[],[],none⟩
theorem rates : definedRates d w := by
  intro z hz i
  have eq : z = 0 := Finset.mem_singleton.mp hz
  subst z
  have fl : ⌊w.now/d.gap⌋ = (3 : Int) := by
    change ⌊(3:ℝ)/1⌋ = (3:Int)
    norm_num
  fin_cases i <;> norm_num [bins,fl,show w.stats = past++[⟨3,0,[0],[]⟩] from rfl,past,List.filter]
theorem noIdle : (estimate d w).idle 0 = [] := by rfl
theorem noDispatch (pos : Bool) (u : Reposition p) : ¬legal d pos (estimate d w) u := by
  intro h
  obtain ⟨hi,m,hm,h1⟩ := h.2.2.2.1 0 (Finset.mem_singleton_self _)
  have eq : u.assign 0 = 0 := Finset.mem_singleton.mp hi
  have hz := h.2.2.2.2.2.1
  change (∑ j ∈ ({0}: Finset Nat), ∑ i : Fin 1, u.use j i) =
     (∑ j ∈ ({0}: Finset Nat), (((estimate d w).idle j).length : ℝ)) at hz
  rw [Finset.sum_singleton,Finset.sum_singleton,noIdle,Fin.sum_univ_one] at hz
  have em : m = 0 := Subsingleton.elim _ _
  rw [em] at h1
  let g : Nat → ℝ := fun j => u.use j 0
  change g (u.assign 0) = 1 at h1
  rw [eq] at h1
  change g 0 = (([] : List Nat).length : ℝ) at hz
  norm_num [h1] at hz
theorem triggered : ¬(w.now ≤ max ((w.epoch:ℝ)*d.gap) d.warmup) := by norm_num [d,w]
theorem frozenStops (pos : Bool) (z : World p) (h : relocate d pos w z) :
    z.halt = some .noRelocation := by
  have h0 : w.halt.isSome = false := rfl
  rw [relocate,h0,decide_eq_false triggered] at h
  simp only [Bool.false_or,Bool.false_eq_true,if_false,if_pos rates] at h
  rcases h with ⟨u,hu,_⟩ | ⟨_,rfl⟩
  · exact False.elim (noDispatch pos u hu.1)
  · rfl
theorem noFrozenContinuation (neg pos : Bool) (z : World p) (h : relocate d pos w z)
    (tail : List (World p)) : ¬Candidate.replay d neg pos z tail ∧ ¬complete d neg pos z tail := by
  have blocked : ¬ z.halt.isNone = true := by rw [frozenStops pos z h]; simp
  cases tail with
  | nil => exact ⟨fun c => blocked c.1,fun c => blocked c.1⟩
  | cons a l => exact ⟨fun c => blocked c.1.1,fun c => blocked c.1.1⟩
-- Original no_solution records infeasibility and calls for continuing the committed trip.
def keep : World p := {w with epoch := 1, relocations := [(3,estimate d w,none)]}
def picked : World p := physical d (moveTo d keep 3) car
def passenger : Car := ⟨0,0,[{leg with boarded := some 3}],[⟨0,false⟩],none⟩
def finished : World p := physical d (moveTo d picked 4) {passenger with x := 1}
theorem trueCost : evaluate d 3 idle [leg] route false =
    some ⟨4,1,[],1,[⟨0,true,3,o,0⟩,⟨0,false,4,dest,0⟩]⟩ := by
  norm_num [evaluate,route,leg,idle,o,dest,road,d,List.foldlM]
theorem firstEvent : nextEvent d keep = some (3,.car 0) := by
  norm_num [nextEvent,keep,w,due,target,headStop,car,leg,route,o,road,d,best]
theorem keepCar : (moveTo d keep 3).cars = [car] := by
  norm_num [moveTo,keep,w,due,target,headStop,car,leg,route,o,road,d]
theorem afterPick : picked.cars = [passenger] := by
  unfold picked
  norm_num [physical,replaceCar,keepCar,moveTo,keep,w,passenger,car,leg,route,headStop,target,o,road,d]
theorem lastEvent : nextEvent d picked = some (4,.car 0) := by
  have t : picked.now = 3 := rfl
  have q : picked.queue = [] := rfl
  unfold nextEvent
  rw [afterPick,q]
  norm_num [due,target,headStop,passenger,leg,route,dest,road,d,best,t]
theorem arrive : (moveTo d picked 4).cars = [{passenger with x := 1}] := by
  have t : picked.now = 3 := rfl
  unfold moveTo
  simp only [afterPick,t]
  norm_num [due,target,headStop,passenger,leg,dest,road,d]
theorem discharge (neg pos : Bool) :
    step d neg pos keep picked ∧ step d neg pos picked finished ∧
    (0,(4:ℝ)) ∈ finished.completions ∧ ends d finished := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,?_,?_⟩
  · rw [firstEvent]; exact ⟨car,by rw [keepCar];rfl,rfl⟩
  · rw [lastEvent]; exact ⟨{passenger with x:=1},by rw [arrive];rfl,rfl⟩
  · exact List.mem_cons_self _ _
  · refine ⟨rfl,?_,?_⟩
    · have hcars : finished.cars = [⟨0,1,[],[],none⟩] := by
        simp [finished,physical,arrive,replaceCar,passenger,leg,headStop]
      have hq : finished.queue = [] := rfl
      unfold nextEvent
      rw [hcars,hq]
      rfl
    · have h : finished.completions = [(0,4)] := rfl
      have hc : finished.choices = [(3,0,choice)] := rfl
      unfold delivered
      rw [h,hc]
      simp [d,req,idle,choice]
#print axioms rates
#print axioms noDispatch
#print axioms noFrozenContinuation
#print axioms discharge
end Search495
end

-- R22 amendment: no_solution reports an empty feasible set without
-- deleting trips, fabricating an all-zero flow, or aborting the clock.
noncomputable section
open Classical TransitReplay
namespace Search495.Repair

def report {q : Parameter} (d : Input q) (a : World q) : World q :=
  {a with epoch := a.epoch+1,
          relocations := a.relocations++[(a.now,estimate d a,none)]}

def p2 {q : Parameter} (d : Input q) (pos : Bool) (a z : World q) : Prop :=
  if a.halt.isSome || decide (a.now ≤ max ((a.epoch:ℝ)*d.gap) d.warmup) then z=a
  else if definedRates d a then
    (∃ r, optimal d pos (estimate d a) r ∧ z=applyRelocation a (estimate d a) r) ∨
    ((∀ r, ¬ legal d pos (estimate d a) r) ∧ z=report d a)
  else z={a with halt:=some .undefinedRates}

theorem infeasible {q : Parameter} (d : Input q) (pos : Bool) (a z : World q)
    (ha : a.halt = none)
    (ht : ¬ (a.now ≤ max ((a.epoch:ℝ)*d.gap) d.warmup))
    (hr : definedRates d a) (impossible : ∀ r, ¬ legal d pos (estimate d a) r) :
    p2 d pos a z ↔ z=report d a := by
  rw [p2,ha,decide_eq_false ht]
  simp only [Option.isSome_none,Bool.false_or,Bool.false_eq_true,if_false,if_pos hr]
  constructor
  · rintro (⟨r,h,_⟩|⟨_,h⟩)
    · exact False.elim (impossible r h.1)
    · exact h
  · intro e
    exact Or.inr ⟨impossible,e⟩

theorem sameElsewhere {q : Parameter} (d : Input q) (pos : Bool) (a z : World q)
    (h : definedRates d a → ∃ r, legal d pos (estimate d a) r) :
    p2 d pos a z ↔ relocate d pos a z := by
  unfold p2 relocate
  split
  · rfl
  · split
    · next hr =>
      obtain ⟨r,hl⟩ := h hr
      have hn : ¬(∀ s, ¬ legal d pos (estimate d a) s) := fun k => k r hl
      simp [hn]
    · rfl

-- The event queue is shared by the two readings. Only the P2 outcome
-- handling changes. Both ordinary and induced rail-exit requests use it.
def advance {q : Parameter} (d : Input q) (negative positive : Bool) (w next : World q) : Prop :=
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
        | .enter r => p2 d positive (assignRequest d negative w'' r false) next
        | .exit r => p2 d positive (assignRequest d negative w'' r true) next

def replay {q : Parameter} (d : Input q) (negative positive : Bool)
    (finish : World q → Prop) (a : World q) : List (World q) → Prop
  | [] => a.halt.isNone ∧ nextEvent d a = none ∧ finish a
  | x::xs => advance d negative positive a x ∧ replay d negative positive finish x xs

def referenceFeas {q : Parameter} (d : Input q) (π : Plan q) : Prop :=
  ∀ neg pos, replay d neg pos (delivered d) (initial d) (π neg pos)
def refModel (q : Parameter) : ModelJudge.Model (Input q) (Plan q) Unit :=
  {(TransitReplay.model q) with feasible := referenceFeas}
def candidateFeas {q : Parameter} (d : Input q) (π : Plan q) : Prop :=
  ∀ neg pos, replay d neg pos (Candidate.mandatory d) (initial d) (π neg pos)
def candidateModel (q : Parameter) : ModelJudge.Model (Input q) (Plan q) Unit :=
  {(submitted q) with feasible := candidateFeas}

theorem physicalStep {q : Parameter} (d : Input q) (neg pos : Bool)
    (a z : World q) (t : ℝ) (i : ℕ) (h : nextEvent d a = some (t,.car i)) :
    advance d neg pos a z ↔ step d neg pos a z := by
  rw [advance,step,h]

def selected (neg : Bool) : Choice := {choice with score := polarity neg 1}
def assigned (neg : Bool) : World p := {w with choices := [(3,0,selected neg)]}
theorem nextInitial : nextEvent d (initial d) = some (3,.queued 0) := by
  rfl
def enter : World p := {moveTo d (initial d) 3 with queue := []}
theorem direct : inserted d 3 idle [leg] = some (route,⟨4,1,[],1,[⟨0,true,3,o,0⟩,⟨0,false,4,dest,0⟩]⟩) := by
  norm_num [inserted,sorted,best,candidates,route,leg,dest,o,d,road,evaluate,idle,List.foldlM,
    lexlt,sequenceKey,rankRoute,cost,routeCost,Nat.factorial,improve,List.range_succ,List.takeWhile,List.bind,List.take,List.drop]
theorem chosen (neg : Bool) : dispatch d neg 3 [idle] req 0 false = some (selected neg) := by
  have old : evaluate d 3 idle [] [] false = some ⟨3,0,[],0,[]⟩ := by rfl
  unfold dispatch
  have i : inserted d 3 idle [⟨req,.direct,none,req.origin,req.dest,req.desired,0,none⟩] =
      some (route,⟨4,1,[],1,[⟨0,true,3,o,0⟩,⟨0,false,4,dest,0⟩]⟩) := direct
  have hd : d.trains = [] := rfl
  have hcar : idle.legs = [] := rfl
  have hr : idle.route = [] := rfl
  have ht : road d idle.x req.origin.pos ≤ d.radius := by norm_num [d,idle,road,req,o]
  simp only [hd,ride,hcar,hr,old,not_lt_of_ge ht,i,List.filter_nil,List.bind,List.filterMap_cons,List.filterMap_nil,List.nil_append, Option.bind_some,Option.some_bind,List.find?]
  norm_num [ride,best,selected,choice,cost,d,routeCost,req,idle,road,route,o,dest] <;> rfl
theorem issued (neg : Bool) : assignRequest d neg enter req false = assigned neg := by
  unfold assignRequest
  have h : enter.cars = [idle] := rfl
  have ht : enter.now = 3 := rfl
  have hroot : req.root = 0 := rfl
  rw [show enter.now = 3 from ht,show enter.cars = [idle] from h]
  simp only [hroot,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero]
  rw [chosen]
  norm_num [assigned,selected,enter,moveTo,initial,w,car,choice,leg,idle,target,headStop,d,req,o,dest] <;> rfl
theorem firstStep (pos : Bool) (z : World p) :
    step d false pos (initial d) z ↔ relocate d pos w z := by
  rw [step,nextInitial]
  have h : (moveTo d (initial d) 3).queue = [⟨3,.enter req⟩] := rfl
  simp only [h,List.get?_cons_zero,Option.some.injEq,exists_eq_left']
  have h0 : assignRequest d false enter req false = w := issued false
  rw [←h0]
  exact and_iff_right rfl
theorem allFrozenImpossible :
    ¬(∃ π, (WholeReference.model p).feasible d π) ∧ ¬(∃ π, (submitted p).feasible d π) := by
  constructor
  · rintro ⟨π,hπ⟩
    have q := hπ false false
    change complete d false false (initial d) (π false false) at q
    generalize π false false = xs at q
    cases xs with
    | nil => exact (show nextEvent d (initial d) ≠ none by rw [nextInitial]; simp) q.2.1
    | cons z zs => exact (noFrozenContinuation false false z ((firstStep false z).mp q.1) zs).2 q.2
  · rintro ⟨π,hπ⟩
    have q := hπ false false
    change Candidate.replay d false false (initial d) (π false false) at q
    generalize π false false = xs at q
    cases xs with
    | nil => exact (show nextEvent d (initial d) ≠ none by rw [nextInitial]; simp) q.2.1
    | cons z zs => exact (noFrozenContinuation false false z ((firstStep false z).mp q.1) zs).1 q.2
#print axioms allFrozenImpossible

def recorded (neg : Bool) := report d (assigned neg)
def boarding (neg : Bool) := physical d (moveTo d (recorded neg) 3) car
def endpoint (neg : Bool) := physical d (moveTo d (boarding neg) 4) {passenger with x:=1}

theorem firstCorrected (neg pos : Bool) (z : World p) :
    advance d neg pos (initial d) z ↔ z=recorded neg := by
  have hc : p2 d pos (assigned neg) z ↔ z=recorded neg :=
    infeasible d pos (assigned neg) z rfl triggered rates (noDispatch pos)
  rw [advance,nextInitial]
  have h : (moveTo d (initial d) 3).queue = [⟨3,.enter req⟩] := rfl
  simp only [h,List.get?_cons_zero,Option.some.injEq,exists_eq_left']
  rw [← hc,← issued]
  exact and_iff_right rfl

theorem service (neg pos : Bool) :
    advance d neg pos (recorded neg) (boarding neg) ∧
    advance d neg pos (boarding neg) (endpoint neg) ∧
    (endpoint neg).halt.isNone ∧ nextEvent d (endpoint neg) = none ∧
    (endpoint neg).completions = [(0,4)] ∧
    (endpoint neg).relocations = [(3,estimate d w,none)] := by
  have hm : nextEvent d (recorded neg) = some (3,.car 0) := firstEvent
  have hn : nextEvent d (boarding neg) = some (4,.car 0) := lastEvent
  rw [physicalStep _ _ _ _ _ _ _ hm,physicalStep _ _ _ _ _ _ _ hn]
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,rfl,?_,rfl,rfl⟩
  · rw [hm]
    have h : (moveTo d (recorded neg) 3).cars = [car] := keepCar
    exact ⟨car,by rw [h];rfl,rfl⟩
  · rw [hn]
    have h : (moveTo d (boarding neg) 4).cars = [{passenger with x:=1}] := arrive
    exact ⟨{passenger with x:=1},by rw [h];rfl,rfl⟩
  · exact (discharge neg pos).2.2.2.2.1

theorem verified (neg : Bool) :
    delivered d (endpoint neg) ∧ Candidate.mandatory d (endpoint neg) := by
  have h : (endpoint neg).completions = [(0,4)] := rfl
  have hc : (endpoint neg).choices = [(3,0,selected neg)] := rfl
  unfold delivered Candidate.mandatory
  rw [h,hc]
  simp [d,req,idle,selected,choice]

def trace : Plan p := fun neg _ => [recorded neg,boarding neg,endpoint neg]
theorem restored :
    (refModel p).feasible d trace ∧ (candidateModel p).feasible d trace := by
  constructor
  · intro neg pos
    obtain ⟨h1,h2,h3,h4,_⟩ := service neg pos
    exact ⟨(firstCorrected neg pos _).mpr rfl,h1,h2,h3,h4,(verified neg).1⟩
  · intro neg pos
    obtain ⟨h1,h2,h3,h4,_⟩ := service neg pos
    exact ⟨(firstCorrected neg pos _).mpr rfl,h1,h2,h3,h4,(verified neg).2⟩
#print axioms infeasible
#print axioms sameElsewhere
#print axioms issued
#print axioms service
#print axioms restored
end Search495.Repair
end

-- Start of r23 mathematical audit
noncomputable section
namespace R23Rebalance
open TransitReplay
open scoped BigOperators
variable {p : TransitReplay.Parameter} {d : TransitReplay.Input p} {pos : Bool}
    {e : Epoch} {x : Reposition p}

-- Fractional occupancy is permitted. Conservation forces every zone's final
-- balance inequality to be tight, including zones receiving no new demand.
theorem conservation (h : legal d pos e x) (j : Zone) (hj : j ∈ p.zones) :
    (∑ m, x.use j m) + (∑ k ∈ p.zones, (x.flow j k : ℝ)) =
    (e.idle j).length + (∑ k ∈ p.zones, (x.flow k j : ℝ)) := by
  obtain ⟨_,_,_,_,_,tot,_,localBound⟩ := h
  have total :
      (∑ i ∈ p.zones, ((∑ m, x.use i m) + (∑ k ∈ p.zones, (x.flow i k : ℝ)))) =
      ∑ i ∈ p.zones, (((e.idle i).length : ℝ) + (∑ k ∈ p.zones, (x.flow k i : ℝ))) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,tot]
    exact congrArg _ (Finset.sum_comm)
  by_contra hn
  have lt := Finset.sum_lt_sum localBound ⟨j,hj,lt_of_le_of_ne (localBound j hj) hn⟩
  exact ne_of_lt lt total

theorem idleNeeded (h : legal d pos e x) (i : Zone) (hi : i ∈ p.zones) :
    1 ≤ ∑ j ∈ p.zones, ((e.idle j).length : ℝ) := by
  obtain ⟨_,nonneg,_,ha,_,tot,_,_⟩ := h
  obtain ⟨hj,m,_,hm⟩ := ha i hi
  rw [← tot, ← hm]
  have nn : ∀ j ∈ p.zones, 0 ≤ ∑ a, x.use j a :=
    fun j hj => Finset.sum_nonneg fun a _ => (nonneg j hj a).1
  exact le_trans
    (Finset.single_le_sum (f:=x.use (x.assign i))
      (fun a _ => (nonneg _ hj a).1) (Finset.mem_univ m))
    (Finset.single_le_sum nn hj)

theorem noFleet (hd : TransitReplay.Input p) (positive : Bool) (w : World p)
    (i : Zone) (hi : i ∈ p.zones)
    (empty : ∀ z ∈ p.zones, (estimate hd w).idle z = []) :
    ¬ ∃ a, legal hd positive (estimate hd w) a := by
  rintro ⟨a,ha⟩
  have h := idleNeeded ha i hi
  have hz : (∑ z ∈ p.zones, (((estimate hd w).idle z).length : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rw [empty z hz]
    simp
  rw [hz] at h
  norm_num at h

-- The full delivery record implies the weaker terminal check. For histories
-- without any two-leg commitment no further log reconstruction is needed.
theorem terminal (w : World p) (hd : TransitReplay.Input p) :
    (delivered hd w → Candidate.mandatory hd w) ∧
    ((∀ a ∈ w.choices, a.2.2.mode ≠ .both) →
       (delivered hd w ↔ Candidate.mandatory hd w)) := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,?_⟩
    intro item hi hm
    obtain ⟨_,_,_,_,z,hz,he,_,hh,hs⟩ := c item hi hm
    exact ⟨z,hz,he,hh,hs⟩
  · intro h
    unfold delivered Candidate.mandatory
    exact ⟨fun a => ⟨a.1,a.2.1,fun v hv hb => False.elim (h v hv hb)⟩,
           fun a => ⟨a.1,a.2.1,fun v hv hb => False.elim (h v hv hb)⟩⟩
#print axioms conservation
#print axioms idleNeeded
#print axioms noFleet
#print axioms terminal
end R23Rebalance
end

-- Start R24
namespace Rail24
open Search495.Repair TransitReplay Classical
noncomputable section
variable {p : Parameter}
abbrev Log := List (ℕ × Rail × ℝ × ℝ)
def witness (r : Log) (id : ℕ) (t : ℝ) := ∃ a b, (id,a,b,t) ∈ r
def recorded (q : List TransitReplay.Event) (r : Log) :=
  ∀ e ∈ q, ∀ b, e.kind = .exit b → witness r b.root e.t
def choicesOK (x : List (ℝ × ℕ × Choice)) (r : Log) :=
  ∀ a ∈ x, a.2.1%2=1 → a.2.2.mode = .direct ∧ witness r (a.2.1/2) a.1
def valid (w : World p) := recorded w.queue w.railLog ∧ choicesOK w.choices w.railLog
theorem start (d : Input p) : valid (initial d) := by
  unfold valid recorded choicesOK initial
  simp
theorem finish (d : Input p) (w : World p) (hv : valid w) :
    delivered d w ↔ Candidate.mandatory d w := by
  refine ⟨(R23Rebalance.terminal w d).1,?_⟩
  rintro ⟨a,b,c⟩
  refine ⟨a,b,?_⟩
  intro item hi hm
  obtain ⟨z,hz,e,hz',leg,hl,he⟩ := c item hi hm
  have even : item.2.1%2 ≠ 1 := fun h => by
    have h' := (hv.2 item hi h).1
    rw [hm] at h'
    contradiction
  obtain ⟨u,t,ht⟩ := (hv.2 z hz (by omega)).2
  rw [show z.2.1/2 = item.2.1/2 by omega] at ht
  exact ⟨u,t,z.1,ht,z,hz,e,rfl,hz',leg,hl,he⟩

theorem emitted (d : Input p) (w : World p) (l : Leg) (r : Rail) (t : ℝ) (h : valid w) :
    valid (railEvent d w l r t) := by
  let k := arrival r t
  have keep {i s} : witness w.railLog i s →
      witness (w.railLog ++ [(l.request.root,r,k-r.transit,k)]) i s := by
    rintro ⟨a,b,hab⟩
    exact ⟨a,b,List.mem_append.mpr (Or.inl hab)⟩
  constructor
  · intro e he b hb
    simp only [railEvent] at he
    cases hm : l.mode <;> simp [hm] at he
    · exact keep (h.1 e he b hb)
    · exact keep (h.1 e he b hb)
    · rcases he with h₁|rfl
      · exact keep (h.1 _ h₁ _ hb)
      · contradiction
    · rcases he with h₁|rfl
      · exact keep (h.1 _ h₁ _ hb)
      · cases hb
        exact ⟨r,k-r.transit,List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))⟩
  · intro a ha ho
    exact ⟨(h.2 a ha ho).1,keep (h.2 a ha ho).2⟩

theorem throughCar (d : Input p) (w : World p) (v : Car) (h : valid w) :
    valid (physical d w v) := by
  unfold physical
  split
  · exact h
  · dsimp only
    split
    · exact h
    · split <;> first | apply emitted; exact h | exact h

theorem exitOnly (d : Input p) (neg : Bool) (w : World p) (q : Request) (j : ℕ) (c : Choice)
    (h : dispatch d neg w.now w.cars q j true = some c) : c.mode = .direct := by
  cases he : ride d neg w.now w.cars q j q.origin q.dest q.desired <;>
    simp [dispatch,he,best,Id.run] at h
  rw [←h]

theorem assignedOK (d : Input p) (neg : Bool) (w : World p) (q : Request) (b : Bool)
    (h : valid w) (e : b = true → witness w.railLog q.root w.now) :
    valid (assignRequest d neg w q b) := by
  unfold assignRequest
  dsimp only
  split
  · exact h
  · rename_i c hc
    have hh : choicesOK (w.choices ++ [(w.now,2*q.root + if b then 1 else 0,c)]) w.railLog := by
      intro a ha ho
      rcases List.mem_append.mp ha with h₁|h₁
      · exact h.2 a h₁ ho
      obtain rfl := List.mem_singleton.mp h₁
      cases b
      · simp only [Bool.false_eq_true,if_false] at ho
        omega
      · refine ⟨exitOnly d neg w q _ _ hc,?_⟩
        change witness w.railLog ((2*q.root+1)/2) w.now
        rw [show (2*q.root+1)/2 = q.root by omega]
        exact e rfl
    split <;> first | apply emitted; exact ⟨h.1,hh⟩ | exact ⟨h.1,hh⟩

theorem rebalanced (d : Input p) (b : Bool) (w z : World p) (h : valid w) (he : p2 d b w z) :
    valid z := by
  unfold p2 at he
  split at he
  · subst z; exact h
  · split at he
    · rcases he with ⟨r,_,rfl⟩|⟨_,rfl⟩ <;> exact h
    · subst z; exact h

theorem chosen {α : Type} (key : α → List ℝ) (xs : List α) (a : α)
    (h : best key xs = some a) : a ∈ xs := by
  unfold best at h
  generalize h0 : (none : Option α) = q at h
  have aux : q = some a → False := by subst q; simp
  clear h0
  induction xs generalizing q with
  | nil => exact False.elim (aux h)
  | cons v vs ih =>
    by_cases eq : v = a
    · simp [eq]
    apply List.mem_cons_of_mem
    rw [List.foldl_cons] at h
    apply ih _ h
    cases q with
    | none => simpa using eq
    | some c =>
      dsimp only
      split
      · simpa using eq
      · exact aux

lemma enumIndex {α : Type} (xs : List α) (n j : ℕ) (b : α)
    (hb : (j,b) ∈ xs.enumFrom n) : ∃ k, j = n+k ∧ xs.get? k = some b := by
  induction xs generalizing n with
  | nil => simp [List.enumFrom] at hb
  | cons a r ih =>
    change (j,b) ∈ (n,a) :: r.enumFrom (n+1) at hb
    rcases List.mem_cons.mp hb with e|h
    · cases e
      exact ⟨0,rfl,rfl⟩
    · obtain ⟨k,hk,he⟩ := ih (n+1) h
      exact ⟨k+1,by omega,he⟩

lemma getMem {α : Type} (xs : List α) (i : ℕ) (a : α) (h : xs.get? i = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> cases h
  | cons b r ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self _ _
    | succ i => exact List.mem_cons_of_mem _ (ih i h)

theorem atTime (d : Input p) (w : World p) (i : ℕ) (t : ℝ) (e : TransitReplay.Event)
    (h : nextEvent d w = some (t,.queued i)) (hg : w.queue.get? i = some e) :
    e.t = t := by
  unfold nextEvent at h
  dsimp only at h
  have hm := chosen _ _ _ h
  rcases List.mem_append.mp hm with hv|hq
  · obtain ⟨a,_,ha⟩ := (List.mem_filterMap _ _).mp hv
    cases he : due d w a.2 <;> simp [he] at ha
  · obtain ⟨⟨j,b⟩,hb,he⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq,Pending.queued.injEq] at he
    obtain ⟨ht,rfl⟩ := he
    obtain ⟨k,hk,eq⟩ := enumIndex w.queue 0 j b hb
    rw [show k = j by omega,hg] at eq
    cases eq
    exact ht

theorem nextOK (d : Input p) (n b : Bool) (w z : World p) (h : valid w) (he : advance d n b w z) :
    valid z := by
  obtain ⟨_,he⟩ := he
  split at he
  · contradiction
  · rename_i t what evt
    cases what with
    | car i =>
      obtain ⟨v,_,rfl⟩ := he
      exact throughCar _ _ _ h
    | queued i =>
      obtain ⟨e,hg,hr⟩ := he
      have hm : w.queue.get? i = some e := hg
      have ht := atTime d w i t e evt hm
      let w' := {moveTo d w t with queue := w.queue.take i ++ w.queue.drop (i+1)}
      have hh : valid w' := by
        refine ⟨?_,h.2⟩
        intro a ha r er
        apply h.1 a _ r er
        rcases List.mem_append.mp ha with h₁|h₁
        · exact List.mem_of_mem_take h₁
        · exact List.mem_of_mem_drop h₁
      dsimp only at hr
      split at hr
      · subst z; exact hh
      · exact rebalanced d b _ _ (assignedOK d n w' _ false hh (by simp)) hr
      · rename_i r er
        have ev := h.1 e (getMem _ _ _ hm) r er
        rw [ht] at ev
        exact rebalanced d b _ _ (assignedOK d n w' r true hh (fun _ => ev)) hr

theorem completeBridge (d : Input p) (n b : Bool) (w : World p) (xs : List (World p))
    (h : valid w) :
    replay d n b (delivered d) w xs ↔ replay d n b (Candidate.mandatory d) w xs := by
  induction xs generalizing w with
  | nil => simp only [replay,finish d w h]
  | cons z zs ih =>
    rw [replay,replay]
    exact and_congr_right (fun he => ih _ (nextOK d n b w z h he))

theorem allPlans (d : Input p) (x : Plan p) :
    referenceFeas d x ↔ candidateFeas d x := by
  unfold referenceFeas candidateFeas
  exact forall_congr' (fun n => forall_congr' (fun b => completeBridge d n b _ _ (start d)))
#print axioms finish
#print axioms emitted
#print axioms assignedOK
#print axioms nextOK
#print axioms completeBridge
#print axioms allPlans
end
end Rail24

namespace Rail24
open TransitReplay Search495.Repair Classical
noncomputable section
variable {p : Parameter} (d : Input p)
-- A queued future external arrival is not observable. A rail exit generated by a
-- committed leg, in contrast, really is a known future request.
def committed (w : World p) :=
  w.queue.filterMap (fun e => match e.kind with
    | .exit r => some (e.t,r.origin.zone)
    | _ => none)
structure Observation where
  now : ℝ
  epoch : ℕ
  cars : List Car
  stats : List Bin
  exits : List (ℝ × Zone)
def observe (w : World p) : Observation := ⟨w.now,w.epoch,w.cars,w.stats,committed w⟩

theorem known (w v : World p) (e : observe w = observe v) :
    (∀ n q j b, dispatch d n w.now w.cars q j b = dispatch d n v.now v.cars q j b) ∧
    (definedRates d w ↔ definedRates d v) ∧ estimate d w = estimate d v := by
  have time : w.now = v.now := congrArg Observation.now e
  have cars : w.cars = v.cars := congrArg Observation.cars e
  have stats : w.stats = v.stats := congrArg Observation.stats e
  have future : committed w = committed v := congrArg Observation.exits e
  have ft : anticipated d w = anticipated d v := by
    unfold anticipated
    dsimp only
    rw [time,cars]
    exact congrArg (fun q => q ++ _) future
  have hist : bins d w = bins d v := by
    funext z i
    simp only [bins,time,stats]
  exact ⟨by simp only [time,cars,implies_true],by simp only [definedRates,hist],
    by simp only [estimate,time,hist,cars,ft]⟩

def stepChoice (b : Bool) (w : World p) (x : Option (Reposition p)) :=
  max ((w.epoch:ℝ)*d.gap) d.warmup < w.now ∧ definedRates d w ∧
    match x with
    | none => ∀ r, ¬legal d b (estimate d w) r
    | some r => optimal d b (estimate d w) r
theorem information (w v : World p) (e : observe w = observe v) (b : Bool) :
    stepChoice d b w = stepChoice d b v := by
  have time : w.now = v.now := congrArg Observation.now e
  have epoch : w.epoch = v.epoch := congrArg Observation.epoch e
  obtain ⟨_,h1,h2⟩ := known d w v e
  funext x
  apply propext
  simp only [stepChoice,time,epoch,h1,h2]

-- Durations are actual nonnegative ride times. Derive strict positivity
-- precisely when the denominator is defined, without filling missing bins.
def genuine (w : World p) :=
  ∀ z ∈ p.zones, ∀ k, ∀ r ∈ (bins d w z k).2, 0 ≤ r
def definedUpdate (w : World p) :=
  ∀ z ∈ p.zones, ∀ k, 0 < d.gap ∧ 0 < (bins d w z k).2.sum ∧ 0 < (bins d w z k).1.length
theorem updateDomain (w : World p) (h : genuine d w) : definedRates d w ↔ definedUpdate d w := by
  constructor
  · intro ok z hz k
    obtain ⟨ha,_,hn⟩ := ok z hz k
    exact ⟨d.valid.2.2.1,lt_of_le_of_ne (List.sum_nonneg (h z hz k)) (Ne.symm hn),
      List.length_pos.mpr ha⟩
  · intro ok z hz k
    obtain ⟨_,hr,ha⟩ := ok z hz k
    refine ⟨List.length_pos.mp ha,?_,hr.ne'⟩
    intro bad
    simp [bad] at hr

-- One shared tie selection for any number of paths. Reads the observation only.
abbrev Selector (p : Parameter) := Bool → Observation → Option (Reposition p)
theorem selecting (f : Selector p) (w v : World p) (e : observe w = observe v) (b : Bool) :
    f b (observe w) = f b (observe v) ∧
    (stepChoice d b w (f b (observe w)) ↔ stepChoice d b v (f b (observe v))) := by
  rw [information d _ _ e,e]
  simp
#print axioms known
#print axioms information
#print axioms updateDomain
#print axioms selecting
end
end Rail24


noncomputable section
namespace Queue26
open TransitReplay
open scoped BigOperators
def F (n b : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, (((n-k)*n.factorial*n^b : Nat):ℝ) /
       (k.factorial : ℝ) / x^(n+b+1-k)
theorem decreases (n b : ℕ) (hn : 0 < n) {x y : ℝ} (hx : 0 < x) (h : x < y) :
    F n b y < F n b x := by
  have hs (k : ℕ) (hk : k ∈ Finset.range n) :
      (((n-k)*n.factorial*n^b : Nat):ℝ) / (k.factorial : ℝ) / y^(n+b+1-k) <
      (((n-k)*n.factorial*n^b : Nat):ℝ) / (k.factorial : ℝ) / x^(n+b+1-k) := by
    have hz := Finset.mem_range.mp hk
    have hp : 0 < ((n-k)*n.factorial*n^b : Nat) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (pow_pos hn _)
    have hp' : 0 < (((n-k)*n.factorial*n^b : Nat):ℝ) := by exact_mod_cast hp
    have hm : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact div_lt_div_of_pos_left (div_pos hp' hm) (pow_pos hx _)
      (pow_lt_pow_left h hx.le (by omega))
  exact Finset.sum_lt_sum (fun k hk => (hs k hk).le)
    ⟨0, Finset.mem_range.mpr hn, hs 0 (Finset.mem_range.mpr hn)⟩
theorem uniqueRoot {p : Parameter} (d : Input p) (z : Zone) (hz : z ∈ p.zones)
    (m : Fin (p.slots z)) (x : ℝ) (hx : 0 < x) :
    F (m.val+1) d.waiting x = 1 / (1 - d.reliability) ↔ x = d.intensity z m := by
  have h := d.roots z hz m
  have he : F (m.val+1) d.waiting (d.intensity z m) = 1 / (1-d.reliability) := h.2
  constructor
  · intro e
    rcases lt_trichotomy x (d.intensity z m) with l|l|l
    · exact ((decreases _ d.waiting (Nat.succ_pos m.val) hx l).ne (he.trans e.symm)).elim
    · exact l
    · exact ((decreases _ d.waiting (Nat.succ_pos m.val) h.1 l).ne (e.trans he.symm)).elim
  · rintro rfl; exact he
theorem isolate {p : Parameter} (d : Input p) (z : Zone) (hz : z ∈ p.zones)
    (m : Fin (p.slots z)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 1/(1-d.reliability) ≤ F (m.val+1) d.waiting a)
    (hu : F (m.val+1) d.waiting b ≤ 1/(1-d.reliability)) :
    a ≤ d.intensity z m ∧ d.intensity z m ≤ b := by
  have h := d.roots z hz m
  have he : F (m.val+1) d.waiting (d.intensity z m) = 1 / (1-d.reliability) := h.2
  rw [← he] at hl hu
  exact ⟨le_of_not_gt fun g => (decreases _ d.waiting (Nat.succ_pos m.val) h.1 g).not_le hl,
    le_of_not_gt fun g => (decreases _ d.waiting (Nat.succ_pos m.val) hb g).not_le hu⟩
-- Summation by parts converts every real prefix occupancy into the
-- probability-weighted capacity, with no binary rounding.
theorem byParts (y r : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, y (k+1) * (r (k+1)-r k)) =
    (∑ k ∈ Finset.range n, r k * (y k-y (k+1))) + r n*y n - r 0*y 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih];ring
theorem fullPrefix (y : ℕ → ℝ) (n : ℕ) (h0 : y 0 = 1) (hn : y (n+1) = 0) :
    (∑ k ∈ Finset.range (n+1), (y k-y (k+1))) = 1 ∧
    (∑ k ∈ Finset.range (n+1), (k:ℝ)*(y k-y (k+1))) =
      (∑ k ∈ Finset.range n, y (k+1)) := by
  constructor
  · have h : ∀ a, (∑ k ∈ Finset.range a, (y k-y (k+1))) = y 0-y a := by
      intro a
      induction a with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ,ih];ring
    rw [h,h0,hn,sub_zero]
  have h := byParts y (fun k => (k:ℝ)) n
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one,Nat.cast_zero,
    zero_mul,sub_zero] at h
  rw [Finset.sum_range_succ,hn,sub_zero]
  exact h.symm
#print axioms decreases
#print axioms uniqueRoot
#print axioms isolate
#print axioms byParts
#print axioms fullPrefix
end Queue26
end
