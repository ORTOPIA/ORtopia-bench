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
