import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.List.Basic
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
-- import Mathlib.Data.List.Basic
namespace Forecast
open WholeReference
open scoped BigOperators
variable {p : GParam}

/-- Original formula 9 uses three zero-based slices. The middle
    slice starts at a−1 and contains b−a−1 old calls. -/
def insertPair (r : List (Stop p)) (a b : Nat) (u : Person p) :=
  let left := r.take (a-1) ++ [(u,true)]
  let right := r.drop (a-1)
  left ++ right.take (b-a-1) ++ [(u,false)] ++ right.drop (b-a-1)

theorem slices (r : List (Stop p)) (a b : Nat) (u : Person p)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ r.length+2) :
    inserted r a b u = insertPair r a b u := by
  let left := r.take (a-1) ++ [(u,true)]
  let right := r.drop (a-1)
  have len : left.length = a := by simp [left,List.length_take]; omega
  have e : b-1 = left.length + (b-a-1) := by omega
  change (left ++ right).take (b-1) ++ [(u,false)] ++ (left ++ right).drop (b-1) =
    left ++ right.take (b-a-1) ++ [(u,false)] ++ right.drop (b-a-1)
  rw [e,List.take_append_eq_append_take,List.drop_append_eq_append_drop]
  have l : left.length ≤ left.length + (b-a-1) := by omega
  rw [List.take_all_of_le l,List.drop_eq_nil_of_le l,Nat.add_sub_cancel_left,List.nil_append]

/-- Original rows 11 and 12. Check the occupancy at every prefix
    including the end, and track each individual passenger. -/
def allowed (cap : Nat) : Finset (Person p) → List (Stop p) → Prop
  | b, [] => b.card ≤ cap ∧ b = ∅
  | b, s::xs => b.card ≤ cap ∧
    (if s.2 then s.1 ∉ b ∧ allowed cap (insert s.1 b) xs
     else s.1 ∈ b ∧ allowed cap (b.erase s.1) xs)

theorem seats (cap : Nat) (b : Finset (Person p)) (r : List (Stop p)) :
    allowed cap b r ↔ legal cap b r := by
  induction r generalizing b with
  | nil =>
    rw [allowed,legal]
    exact ⟨fun h => h.2,fun e => ⟨by simp [e],e⟩⟩
  | cons s xs ih =>
    cases h : s.2 <;> simp only [allowed,legal,afterStop,h,ih,Bool.false_eq_true,if_false,if_true]

/-- Matrix-free route projection: carry absolute elapsed time from
    the current call. A stop finishing at the new call is completed. -/
def atTime (d : GInput p) (h : H p) (j : V p) (deadline : ℝ) :
    Point → Finset (Person p) → ℝ → List (Stop p) → Anchor p
  | x, b, _, [] => ⟨x,b,[]⟩
  | x, b, t, s::xs =>
    let y := d.location s.1 s.2
    let g := d.travel h j x y
    let leave := t + (g + d.service h j s)
    if deadline < leave then
      if t+g ≤ deadline then ⟨y,b,s::xs⟩
      else ⟨(x.1+(y.1-x.1)*((deadline-t)/g),x.2+(y.2-x.2)*((deadline-t)/g)),b,s::xs⟩
    else atTime d h j deadline y (afterStop b s) leave xs

theorem progress (d : GInput p) (h : H p) (j : V p) (deadline t : ℝ)
    (x : Point) (b : Finset (Person p)) (r : List (Stop p)) :
    atTime d h j deadline x b t r = advance d h j x b r (deadline-t) := by
  induction r generalizing x b t with
  | nil => rfl
  | cons s xs ih =>
    rw [atTime,advance]
    dsimp only
    let y := d.location s.1 s.2
    let g := d.travel h j x y
    let dur := g + d.service h j s
    by_cases e : deadline < t+dur
    · rw [if_pos e,if_neg (show ¬ dur ≤ deadline-t by linarith)]
      by_cases f : t+g ≤ deadline
      · rw [if_pos f,if_neg (show ¬ deadline-t < g by linarith)]
      · rw [if_neg f,if_pos (show deadline-t < g by linarith)]
        simp only [positionAt,mul_comm]
    · rw [if_neg e,if_pos (show dur ≤ deadline-t by linarith),ih]
      rw [sub_add_eq_sub_sub]

/-- Per-stop columns from rows 10, 13 and 18. The stored pickup
    waiting time is the absolute projected clock minus the call time.
    No vehicle's live route or waiting charge is set to zero. -/
structure Row where
  load : Nat
  duration : ℝ
  clock : ℝ
  pickup : Bool

def rows (d : GInput p) (h : H p) (j : V p) :
    Point → Finset (Person p) → ℝ → List (Stop p) → List Row
  | _, _, _, [] => []
  | x, b, t, s::xs =>
    let y := d.location s.1 s.2
    let leg := d.travel h j x y + d.service h j s
    ⟨b.card,leg,t+leg,s.2⟩ :: rows d h j y (afterStop b s) (t+leg) xs

def fee (start : ℝ) (r : Row) :=
  (r.load:ℝ)*r.duration + (if r.pickup then r.clock-start else 0)

theorem fees (d : GInput p) (h : H p) (j : V p) (x : Point) (b : Finset (Person p))
    (t : ℝ) (r : List (Stop p)) :
    ((rows d h j x b (d.issue h+t) r).map (fee (d.issue h))).sum = charge d h j x b t r := by
  induction r generalizing x b t with
  | nil => simp [rows,charge]
  | cons s xs ih =>
    rw [rows,charge,List.map_cons,List.sum_cons]
    dsimp only [fee]
    rw [add_assoc (d.issue h) t,ih]
    simp only [add_sub_cancel_left]

structure Records (p : GParam) where
  plan : GPlan p
  starts : H p → V p → Anchor p
  routes : H p → V p → List (Stop p)

def readout (x : Decision p) : Records p := ⟨x.toPlan,x.before,x.issued⟩
def lift (x : Records p) : Decision p := ⟨x.plan,x.starts,x.routes⟩

def file (d : GInput p) (x : Records p) (h : H p) (v : V p) : Prop :=
  let a := x.starts h v
  (match d.parent h with
  | none => a = d.initial v
  | some k => let r := x.starts k v
              a = atTime d k v (d.issue h) r.position r.aboard (d.issue k) (x.routes k v)) ∧
  (if v=x.plan.vehicle h then
    1 ≤ x.plan.pickRank h ∧ x.plan.pickRank h < x.plan.dropRank h ∧
    x.plan.dropRank h ≤ a.pending.length+2 ∧
    x.routes h v = insertPair a.pending (x.plan.pickRank h) (x.plan.dropRank h) (d.request h)
   else x.routes h v = a.pending) ∧ allowed (d.capacity v) a.aboard (x.routes h v)

theorem legalFile (d : GInput p) (x : Decision p) (h : H p) (v : V p) :
    states d x h v ↔ file d (readout x) h v := by
  unfold states file
  dsimp only [readout]
  apply and_congr
  · cases d.parent h <;> simp only [progress]
  · rw [seats]
    apply and_congr_left
    intro _
    split
    · constructor <;> rintro ⟨a,b,c,e⟩ <;> refine ⟨a,b,c,?_⟩
      · rw [← slices _ _ _ _ a b c]; exact e
      · rw [slices _ _ _ _ a b c]; exact e
    · exact Iff.rfl

def fleet (d : GInput p) (x : Records p) (h : H p) : ℝ :=
  ∑ v, ((rows d h v (x.starts h v).position (x.starts h v).aboard (d.issue h)
    (x.routes h v)).map (fee (d.issue h))).sum

theorem liveCost (d : GInput p) (x : Decision p) (h : H p) :
    fleet d (readout x) h = cost d x h := by
  apply Finset.sum_congr rfl
  intro v _
  simpa only [add_zero] using fees d h v (x.before h v).position
    (x.before h v).aboard 0 (x.issued h v)

/-- Finite input tree. The same old passenger-load and old-clock
    baseline in formula 17 is shared. Each nonroot stage subtracts the
    stored total of its own parent, never an unrelated branch. -/
def original (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Records p
  accepts := fun d => (gold p).accepts d
  feasible := fun d x => (∀ h v, file d x h v) ∧
    ∀ h k, (path d p.extraDepth h).map (fun a => (d.issue a,d.request a)) =
      (path d p.extraDepth k).map (fun a => (d.issue a,d.request a)) →
      (x.plan.vehicle h,x.plan.pickRank h,x.plan.dropRank h) =
      (x.plan.vehicle k,x.plan.pickRank k,x.plan.dropRank k)
  observe := fun _ x => x.plan
  value := fun d x => ∑ h, d.probability h *
    (fleet d x h - (d.parent h).elim (baseline d) (fleet d x))
  sense := .min

theorem same (d : GInput p) (x : Decision p) :
    (gold p).feasible d x ↔ (original p).feasible d (readout x) := by
  simp only [original,gold,WholeReference.model,legalFile,readout,Prod.mk.injEq]

theorem price (d : GInput p) (x : Decision p) :
    (gold p).value d x = (original p).value d (readout x) := by
  simp only [gold,WholeReference.model,original]
  apply Finset.sum_congr rfl
  intro h _
  cases e : d.parent h <;> simp only [e,Option.elim,liveCost]
end Forecast
open Forecast
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x hx => ⟨readout x,(same d x).mp hx,rfl,(price d x).symm⟩
  · exact fun d _ x hx => ⟨lift x,(same d (lift x)).mpr hx,rfl,price d (lift x)⟩
end
#print axioms Forecast.slices
#print axioms Forecast.progress
#print axioms Forecast.fees
#print axioms Forecast.legalFile
#print axioms Forecast.liveCost
#print axioms effective

#check Forecast.slices
#check Forecast.progress
#check Forecast.fees
#check Forecast.legalFile
#check Forecast.liveCost
#check effective
