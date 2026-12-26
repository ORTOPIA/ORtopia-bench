import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace ReplaySoundness
open TransitReplay
theorem traces {p : Parameter} (d : Input p) (s b : Bool) (w : World p) (xs : List (World p)) :
    RecordedDispatch.trace d s b w xs ↔ complete d s b w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rw [RecordedDispatch.trace, complete, ih, and_comm]
    apply and_congr_left
    intro _
    unfold RecordedDispatch.event step
    apply and_congr_right
    intro _
    cases nextEvent d w with
    | none => rfl
    | some e =>
      rcases e with ⟨t,src⟩
      cases src with
      | car i => rfl
      | queued i =>
        apply exists_congr
        intro msg
        apply and_congr_right
        intro _
        cases msg.kind <;> rfl
end ReplaySoundness

/-- All submitted histories, not just the two-state counterexample, must
    respect the dispatcher's clock, physical moves and relocation. -/
theorem sound (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
    (hx : (submitted p).feasible d x) :
    (gold p).feasible d ((submitted p).observe d x) ∧
    (gold p).value d ((submitted p).observe d x) = (submitted p).value d x := by
  refine ⟨?_,rfl⟩
  intro s b
  obtain ⟨tail,h,ht⟩ := hx.1 s b
  change TransitReplay.complete d s b (TransitReplay.initial d) (x s b).tail
  rw [h]
  exact (ReplaySoundness.traces d s b _ _).mp ht

open TransitReplay
def restore {p : GParam} (d : GInput p) (x : GPlan p) : GPlan p :=
  fun s b => initial d :: x s b

theorem exactReplay {p : GParam} (d : GInput p) (x : GPlan p) :
    RecordedDispatch.valid d (restore d x) ↔ (gold p).feasible d x := by
  constructor
  · intro h s b
    obtain ⟨ys,e,t⟩ := h s b
    have a : x s b = ys := (List.cons.inj e).2
    rw [← a] at t
    exact (ReplaySoundness.traces d s b _ _).mp t
  · intro h s b
    exact ⟨_,rfl,(ReplaySoundness.traces d s b _ _).mpr (h s b)⟩

/-- A submitted trace is necessarily the unique lift of its public
    trajectory. Consequently any extra restriction failing on this lift
    rules out *all* representations of the given reference decision. -/
theorem uniqueLift {p : GParam} (d : GInput p) (x : GPlan p)
    (hx : (submitted p).feasible d x) :
    restore d ((submitted p).observe d x) = x := by
  funext s b
  obtain ⟨tail,h,_⟩ := hx.1 s b
  change initial d :: (x s b).tail = x s b
  rw [h]
  rfl

theorem exactGraph {p : GParam} (d : GInput p) (x : GPlan p) :
    PlanGraph.Reachable (submitted p) d x () ↔
    (gold p).feasible d x ∧ (submitted p).feasible d (restore d x) := by
  constructor
  · rintro ⟨y,hy,rfl,_⟩
    rw [uniqueLift d y hy]
    exact ⟨(sound p d y hy).1,hy⟩
  · rintro ⟨_,h⟩
    exact ⟨_,h,rfl,rfl⟩

namespace ActualTrip
open TransitReplay
abbrev par : GParam := ⟨fun _ => 1⟩
def rider : Request := ⟨0,⟨0,false⟩,⟨1,true⟩,0⟩
def d : GInput par := ⟨[0],fun _ => ⟨0,false⟩,[],[(0,⟨10,true⟩)],[rider],[],1,1,1,1,1,1,0,1,1,0,
        fun _ => 0,1,1,fun _ _ => 0,0,0,3/4,fun _ _ => 1/2,
        by norm_num, by simp, by norm_num [rider], by
          intro z m
          have h : m.val = 0 := by have hm : m.val < 1 := m.isLt; omega
          norm_num [h]⟩
theorem rideNone (b : Bool) :
    ride d b 0 (initial d).cars rider 0 rider.origin rider.dest 0 = none := by
  have h : road d 10 rider.origin.pos > d.radius := by norm_num [road,d,rider]
  unfold ride
  simp only [initial, show d.cars = [(0,⟨10,true⟩)] by rfl,
      List.map_cons,List.map_nil,List.filterMap_cons, if_pos h]
  <;> rfl
theorem dispatchNone (b : Bool) :
    dispatch d b 0 (initial d).cars rider 0 false = none := by
  unfold dispatch
  dsimp only
  rw [rideNone]
  rfl
theorem onlyStop (a b : Bool) (w : World par) (hw : step d a b (initial d) w) :
   w.halt = some (.unavailable 0) ∧ w.completions = [] := by
  have ev : nextEvent d (initial d) = some (0,Pending.queued 0) := by rfl
  simp only [step,ev] at hw
  have event : (moveTo d (initial d) 0).queue.get? 0 = some ⟨0,.enter rider⟩ := rfl
  obtain ⟨_,e,he,hw⟩ := hw
  rw [event] at he
  cases he
  let start := { initial d with queue:=[] }
  change relocate d b (assignRequest d a start rider false) w at hw
  have halted : assignRequest d a start rider false = {start with halt:=some (.unavailable 0)} := by
    have no : dispatch d a start.now start.cars rider (2*rider.root + if false then 1 else 0) false = none := dispatchNone a
    unfold assignRequest
    dsimp only
    rw [no] <;> rfl
  rw [halted] at hw
  unfold relocate at hw
  simp only [Option.isSome_some, Bool.true_or, if_true] at hw
  subst w
  exact ⟨rfl,rfl⟩

def stopped : World par :=
  {initial d with queue := [], halt := some (.unavailable 0)}
def failed : GPlan par := fun _ _ => [stopped]

theorem canHalt (a b : Bool) : step d a b (initial d) stopped := by
  have ev : nextEvent d (initial d) = some (0,Pending.queued 0) := by rfl
  simp only [step,ev]
  refine ⟨rfl,⟨0,.enter rider⟩,rfl,?_⟩
  let start := { initial d with queue:=[] }
  change relocate d b (assignRequest d a start rider false) stopped
  have halted : assignRequest d a start rider false = stopped := by
    have no : dispatch d a start.now start.cars rider (2*rider.root + if false then 1 else 0) false = none := dispatchNone a
    unfold assignRequest
    dsimp only
    rw [no] <;> rfl
  rw [halted]
  unfold relocate
  simp only [stopped,Option.isSome_some,Bool.true_or,if_true]

theorem canFail : (gold par).feasible d failed := by
  intro a b
  rw [failed,complete,complete]
  exact ⟨canHalt a b,Or.inl rfl⟩

theorem liftAllowed : (submitted par).feasible d (restore d failed) := by
  have noMoves {a b : Bool} {w : World par} {e : ℝ × Epoch × Option (Reposition par)}
      (hw : w ∈ restore d failed a b) (he : e ∈ w.relocations) : False := by
    simp [restore,failed] at hw
    rcases hw with rfl|rfl <;> exact List.not_mem_nil _ he
  refine ⟨(exactReplay d failed).mpr canFail,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [d]
  · intro a b
    refine ⟨by exact Nat.zero_lt_succ 1, ?_⟩
    intro i hi
    have hi' : i = ⟨0,by exact Nat.zero_lt_succ 1⟩ := Fin.ext hi
    subst i
    exact ⟨rfl,rfl⟩
  · intro a b i j hij
    have j2 : j.val < 2 := j.isLt
    change Fin 2 at i j
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
    subst i
    subst j
    exact ⟨le_rfl,le_rfl⟩
  · rintro a b i r ⟨⟨hi,nonhalt⟩,hr⟩
    change i.val+1 = 2 at hi
    have hi' : i = ⟨1,by exact Nat.lt_succ_self 1⟩ := Fin.ext (Nat.succ.inj hi)
    subst i
    change (some (Exception.unavailable 0) : Option Exception) = none at nonhalt
    contradiction
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim
  · exact fun a b w e _ he => (noMoves (a:=a) (b:=b) he.1.1 he.1.2).elim
  · exact fun a b w e _ _ he => (noMoves (a:=a) (b:=b) he.1.1.1 he.1.1.2).elim
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim

/-- The original submission's mandatory service row requires a
    finite completion for every request. This is a necessary
    consequence, without enforcing any other business restrictions. -/
def served (x : GPlan par) : Prop :=
  ∀ a b, ∃ w ∈ x a b, ∃ t, (0,t) ∈ w.completions

theorem noService (y : GPlan par) (h : (gold par).feasible d y) : ¬ served y := by
  intro service
  obtain ⟨w,hw,t,claim⟩ := service true true
  have hr : complete d true true (initial d) (y true true) := h true true
  cases e : y true true with
  | nil => rw [e] at hw; exact List.not_mem_nil _ hw
  | cons v tail =>
    rw [e] at hw hr
    rw [complete] at hr
    obtain ⟨halt,empty⟩ := onlyStop _ _ _ hr.1
    cases tail with
    | nil =>
      simp only [List.mem_singleton] at hw
      subst w
      simp [empty] at claim
    | cons z rest =>
      have cont := hr.2
      rw [complete] at cont
      have running := cont.1.1
      simp [halt] at running

/-- A positive beta and a real passenger. Both executable versions
    permit an unavailable-vehicle status. Requiring every passenger to
    finish instead would make this case infeasible. -/
theorem mandatoryDifference :
    (gold par).accepts d ∧ d.beta > 0 ∧
    (gold par).feasible d failed ∧ (submitted par).feasible d (restore d failed) ∧
    ¬ ∃ y, (submitted par).feasible d y ∧ served ((submitted par).observe d y) := by
  refine ⟨trivial,by norm_num [d],canFail,liftAllowed,?_⟩
  rintro ⟨y,hy,done⟩
  exact noService _ (sound par d y hy).1 done

/-- Separate public-domain diagnostic. This case is deliberately not
    used as a counterexample on the non-myopic, strictly positive
    beta branch. -/
def edge : GInput par := ⟨[0],fun _ => ⟨0,false⟩,[],[(0,⟨10,true⟩)],[],[],1,1,1,1,1,1,0,0,1,0,
        fun _ => 0,1,1,fun _ _ => 0,0,0,3/4,fun _ _ => 1/2,
        by norm_num, by simp, by norm_num, by
          intro z m
          have h : m.val = 0 := by have hm : m.val < 1 := m.isLt; omega
          norm_num [h]⟩
def idle : GPlan par := fun _ _ => []
theorem base : (gold par).feasible edge idle := by
  intro a b
  rw [idle,complete]
  exact Or.inr rfl
theorem excluded (y : GPlan par) : ¬ (submitted par).feasible edge y :=
  fun h => h.2.1.1 rfl
/-- A necessary portion of original row 21 for all external requests.
    It imposes no conditions on destination checks, transfers, or
    endogenous requests beyond the finite trace, so adding those
    requirements cannot cure a failure of this restricted condition. -/
def mandatory {p : GParam} (u : GInput p) (x : GPlan p) : Prop :=
  ∀ a b, ∀ r ∈ u.requests, ∃ w ∈ x a b, ∃ t, (r.root,t) ∈ w.completions ∧ r.time ≤ t

/-- Every physical trace with the original completion requirement is
    ruled out. This does not depend on any extra AST filter. -/
theorem noMandatoryReplay :
    ¬ ∃ x : GPlan par, RecordedDispatch.valid d x ∧ mandatory d x := by
  rintro ⟨x,valid,must⟩
  have g : (gold par).feasible d (RecordedDispatch.output x) := by
    intro a b
    obtain ⟨tail,h,ht⟩ := valid a b
    change complete d a b (initial d) (x a b).tail
    rw [h]
    exact (ReplaySoundness.traces d a b _ _).mp ht
  apply noService _ g
  intro a b
  obtain ⟨w,hw,t,claim,_⟩ := must a b rider (List.mem_singleton_self _)
  obtain ⟨tail,h,ht⟩ := valid a b
  rw [h,List.mem_cons] at hw
  rcases hw with e|e
  · subst w
    exact (List.not_mem_nil _ claim).elim
  · refine ⟨w,?_,t,claim⟩
    change w ∈ (x a b).tail
    rw [h]
    exact e

def withMandatory (p : GParam) :=
  {submitted p with feasible := fun u x => (submitted p).feasible u x ∧ mandatory u x}

theorem typedSeparation :
    ¬ PlanGraph.Equivalent (submitted par) (withMandatory par) := by
  refine PlanGraph.refOnly d (restore d failed) trivial liftAllowed ?_
  rintro ⟨x,hx,_,_⟩
  exact noMandatoryReplay ⟨x,hx.1.1,hx.2⟩

theorem rawSeparation :
    ¬ PlanGraph.Equivalent (gold par) (withMandatory par) := by
  refine PlanGraph.refOnly d failed trivial canFail ?_
  rintro ⟨x,hx,_,_⟩
  exact noMandatoryReplay ⟨x,hx.1.1,hx.2⟩
end ActualTrip

theorem oldInterface : ¬ PlanGraph.Equivalent (gold ActualTrip.par) (submitted ActualTrip.par) := by
  refine PlanGraph.refOnly ActualTrip.edge ActualTrip.idle trivial ActualTrip.base ?_
  rintro ⟨y,hy,_,_⟩
  exact ActualTrip.excluded y hy

set_option maxHeartbeats 700000
namespace TripGraph
open TransitReplay
variable {p : GParam} {d : GInput p} {a b : Bool} {w v : World p}
abbrev Entry (p : GParam) := ℝ × Epoch × Option (Reposition p)
def certificate (d : GInput p) (b : Bool) (z : Entry p) : Prop :=
  match z.2.2 with
  | some q => legal d b z.2.1 q ∧ ∀ q', legal d b z.2.1 q' →
     transferCost d z.2.1 q ≤ transferCost d z.2.1 q'
  | none => ∀ q, ¬ legal d b z.2.1 q
def ledger (d : GInput p) (b : Bool) (w : World p) :=
  ∀ z ∈ w.relocations, certificate d b z
def progress (d : GInput p) (b : Bool) (w v : World p) :=
  (∀ r ∈ w.completions, r ∈ v.completions) ∧ (ledger d b w → ledger d b v)
theorem idle (f : v.completions = w.completions) (g : v.relocations = w.relocations) :
    progress d b w v := by
  unfold progress ledger
  rw [f,g]
  exact ⟨fun _ h => h,id⟩
theorem finish (x : Nat × ℝ) (f : v.completions = w.completions ++ [x])
    (g : v.relocations = w.relocations) : progress d b w v := by
  unfold progress ledger
  rw [f,g]
  exact ⟨fun _ h => List.mem_append.mpr (.inl h),id⟩
theorem record (z : Entry p) (h : certificate d b z) (f : v.completions = w.completions)
    (g : v.relocations = w.relocations ++ [z]) : progress d b w v := by
  unfold progress ledger
  rw [f,g]
  refine ⟨fun _ t => t,?_⟩
  intro old t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact old t ht
  · rwa [List.mem_singleton.mp ht]
theorem advance (h : progress d b w v) {u : World p} (k : progress d b v u) :
    progress d b w u :=
  ⟨fun _ t => k.1 _ (h.1 _ t),fun t => k.2 (h.2 t)⟩

theorem travel (c : Car) : progress d b w (physical d w c) := by
  unfold physical
  cases headStop c with
  | none => exact idle rfl rfl
  | some q =>
    rcases q with ⟨s,l⟩
    dsimp only
    cases h : s.pick
    · cases l.mode <;> cases l.rail <;> first | exact idle rfl rfl | exact finish (l.request.root,w.now) rfl rfl
    · exact idle rfl rfl
theorem dispatching (r : Request) (u : Bool) :
    progress d b w (assignRequest d a w r u) := by
  unfold assignRequest
  dsimp only
  split
  · exact idle rfl rfl
  · rename_i c _
    cases c.mode <;> cases c.rail <;> exact idle rfl rfl
theorem relocation (h : relocate d b w v) : progress d b w v := by
  unfold relocate at h
  split at h
  · subst v
    exact idle rfl rfl
  split at h
  · rcases h with ⟨q,hq,rfl⟩|⟨hu,rfl⟩
    · exact record (w.now,estimate d w,some q) hq rfl rfl
    · exact record (w.now,estimate d w,none) hu rfl rfl
  · subst v
    exact idle rfl rfl
theorem edge (h : step d a b w v) : progress d b w v := by
  obtain ⟨_,h⟩ := h
  cases e : nextEvent d w with
  | none => rw [e] at h; exact False.elim h
  | some z =>
    rw [e] at h
    rcases z with ⟨t,source⟩
    cases source with
    | car i =>
      obtain ⟨c,_,rfl⟩ := h
      exact advance (v := moveTo d w t) (idle rfl rfl) (travel c)
    | queued i =>
      obtain ⟨msg,_,h⟩ := h
      let m := moveTo d w t
      let q := {m with queue := m.queue.take i ++ m.queue.drop (i+1)}
      have old : progress d b w q := idle rfl rfl
      cases k : msg.kind with
      | walkFinish j =>
         rw [k] at h
         rw [h]
         exact finish (j,t) rfl rfl
      | enter r =>
         rw [k] at h
         have rel : relocate d b (assignRequest d a q r false) v := h
         exact advance old (advance (dispatching (a := a) r false) (relocation rel))
      | exit r =>
         rw [k] at h
         have rel : relocate d b (assignRequest d a q r true) v := h
         exact advance old (advance (dispatching (a := a) r true) (relocation rel))

def last (w : World p) : List (World p) → World p
  | [] => w
  | u::us => last u us
theorem terminal (xs : List (World p)) (h : complete d a b w xs) :
    progress d b w (last w xs) ∧
    (∀ z, z ∈ (last w xs).completions ↔ ∃ v ∈ w::xs, z ∈ v.completions) := by
  induction xs generalizing w with
  | nil =>
    refine ⟨idle rfl rfl,?_⟩
    simp [last]
  | cons u us ih =>
    obtain ⟨he,ht⟩ := h
    have k := ih ht
    have m := advance (edge he) k.1
    refine ⟨m,?_⟩
    intro z
    rw [last]
    constructor
    · intro hz
      obtain ⟨t,gt,e⟩ := (k.2 z).mp hz
      exact ⟨t,List.mem_cons_of_mem _ gt,e⟩
    · rintro ⟨t,gt,e⟩
      rcases List.mem_cons.mp gt with rfl|g
      · exact m.1 z e
      · exact (k.2 z).mpr ⟨t,g,e⟩

def served (d : GInput p) (x : GPlan p) :=
  ∀ a b, ∀ r ∈ d.requests, ∃ t, (r.root,t) ∈ (last (initial d) (x a b)).completions ∧ r.time ≤ t
theorem coverage {x : GPlan p} (h : (gold p).feasible d x) :
    served d x ↔ ActualTrip.mandatory d (restore d x) := by
  constructor
  · intro hx s f r hr
    obtain ⟨t,ht,ge⟩ := hx s f r hr
    obtain ⟨v,hv,ok⟩ := ((terminal _ (h s f)).2 _).mp ht
    exact ⟨v,hv,t,ok,ge⟩
  · intro hx s f r hr
    obtain ⟨v,hv,t,ht,ge⟩ := hx s f r hr
    exact ⟨t,((terminal _ (h s f)).2 _).mpr ⟨v,hv,ht⟩,ge⟩

theorem pricing {x : GPlan p} (h : (gold p).feasible d x) (s f : Bool) :
    ledger d f (last (initial d) (x s f)) := by
  apply (terminal _ (h s f)).1.2
  intro z hz
  exact (List.not_mem_nil _ hz).elim
def recover (d : GInput p) (x : GPlan p) (s f : Bool) : List (ℝ × Option ℝ) :=
  (last (initial d) (x s f)).relocations.map fun z =>
     (z.1,z.2.2.map (transferCost d z.2.1))
abbrev Invoice := Bool → Bool → List (ℝ × Option ℝ)
def paper (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) Invoice where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => (gold p).feasible d x ∧ served d x
  observe := fun _ x => x
  value := recover
  sense := .min
def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) Invoice where
  Raw := fun _ => GPlan p
  accepts := fun _ => True
  feasible := fun d x => RecordedDispatch.valid d x ∧ ActualTrip.mandatory d x
  observe := fun _ x => RecordedDispatch.output x
  value := fun d x => recover d (RecordedDispatch.output x)
  sense := .min
theorem left {x : GPlan p} (h : RecordedDispatch.valid d x) :
    restore d (RecordedDispatch.output x) = x := by
  funext s f
  obtain ⟨xs,hx,_⟩ := h s f
  change initial d :: (x s f).tail = _
  rw [hx]
  rfl
end TripGraph

/-- The paper mandates physical delivery. A halted replay which has not
    delivered the customer is evidence of failure, not a feasible delivery.
    P2 has a price for each stage, not a centralized scalar objective. -/
theorem effective (p : GParam) :
    PlanGraph.Equivalent (TripGraph.paper p) (TripGraph.original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨restore d x,⟨(exactReplay d x).mpr hx.1,(TripGraph.coverage hx.1).mp hx.2⟩,rfl,rfl⟩
  · intro d _ x hx
    have e := TripGraph.left hx.1
    have g := (exactReplay d (RecordedDispatch.output x)).mp (e.symm ▸ hx.1)
    exact ⟨RecordedDispatch.output x,⟨g,(TripGraph.coverage g).mpr (by rw [e]; exact hx.2)⟩,rfl,rfl⟩
end
#print axioms oldInterface
#print axioms TripGraph.edge
#print axioms TripGraph.terminal
#print axioms TripGraph.coverage
#print axioms TripGraph.pricing
#print axioms TripGraph.left
#print axioms exactReplay
#print axioms exactGraph
#print axioms sound
#print axioms ActualTrip.mandatoryDifference
#print axioms effective

#print axioms ActualTrip.noMandatoryReplay
#print axioms ActualTrip.typedSeparation
#print axioms ActualTrip.rawSeparation

#check oldInterface
#check TripGraph.edge
#check TripGraph.terminal
#check TripGraph.coverage
#check TripGraph.pricing
#check TripGraph.left
#check exactReplay
#check exactGraph
#check sound
#check ActualTrip.mandatoryDifference
#check effective
#check ActualTrip.noMandatoryReplay
#check ActualTrip.typedSeparation
#check ActualTrip.rawSeparation
