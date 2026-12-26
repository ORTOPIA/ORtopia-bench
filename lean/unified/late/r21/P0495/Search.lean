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
