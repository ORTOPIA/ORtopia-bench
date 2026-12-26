import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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
-- import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Traffic
open WholeReference Finset
abbrev p : Parameter := ⟨3,6,1,8,2⟩
abbrev V := Node p
abbrev R := Edge p
abbrev E := Episode p
def dest (e : R) : V := ⟨e.val%3,Nat.mod_lt _ (by decide)⟩
def fromV (e : R) : V := ⟨(e.val+(if e.val<3 then 1 else 2))%3,Nat.mod_lt _ (by decide)⟩
def turn (e : R) : Fin 4 :=
  ⟨((dest e).val+(if e.val<3 then 0 else 1))%4,Nat.mod_lt _ (by decide)⟩
def lane (v : V) : R := ⟨v.val,by change v.val<6;have : v.val<3 := v.isLt;omega⟩
def other (v : V) : R := ⟨v.val+3,by change v.val+3<6;have : v.val<3 := v.isLt;omega⟩
def path (u v : V) := if u=v then [] else if fromV (lane v)=u then [lane v] else [other v]
def wave (e : E) (t : ℕ) : List R :=
  if t=0 then [if e=0 then 0 else 1] else if t=5 then [if e=0 then 0 else 3] else []
def d : Input p where
  src := fromV
  dst := dest
  length := fun _ => 1
  lanes := fun _ => 1
  travel := fun _ => 1
  capacity := fun _ => 2
  green := turn
  group := fun _ => 0
  position := fun _ => (0,0)
  neighbors := 0
  controlInterval := 2
  minGreen := 2
  maxGreen := 10
  periodic := 2
  yellow := 1
  red := 0
  baseRate := 1
  multiplier := fun _ => 1
  route := path
  journeys := fun e t => (wave e t.val).map (fun r => [r])
  draws := fun _ _ _ => 0
theorem positive (u : V) (t : ℕ) : 0 < shape p u t := by
  have m (x y : ℝ) : 0 < 1 + 0.23*Real.sin x + 0.13*Real.sin y := by
    norm_num
    linarith [Real.neg_one_le_sin x,Real.neg_one_le_sin y]
  exact m _ _
theorem poisson (e : E) (t : Fin p.seconds) : 0 < demandMass d e t := by
  apply prod_pos
  intro u _
  have m : 0 < poissonMean d u t.val := by
    have z : 0 < ∑ k : Fin p.seconds,shape p u k.val :=
      sum_pos (fun k _ => positive u k.val) univ_nonempty
    have c : 0 < (p.seconds:ℝ) := by norm_num [p]
    exact div_pos (mul_pos (mul_pos (by norm_num [d]) (by norm_num [d])) (positive u _)) (div_pos z c)
  have n : 0 < (((p.nodes-1):ℕ):ℝ) := by norm_num [p]
  dsimp only
  positivity
theorem metric (r : RoadList p) : lengthOf d r = r.length := by
  have all (x : ℝ) : (r.map d.length).foldl (·+·) x = x+r.length := by
    induction r generalizing x with
    | nil => simp
    | cons e r ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      simp [d];ring
  simpa [lengthOf] using all 0
theorem connects : ∀ u v : V,u≠v → ∃ r : R, path u v=[r] ∧ fromV r=u ∧ dest r=v := by decide
theorem routes (u v : V) (ne : u≠v) : links d u v (d.route u v) ∧ shortest d (d.route u v) := by
  obtain ⟨r,a,b,c⟩ := connects u v ne
  change links d u v (path u v) ∧ shortest d (path u v)
  rw [a]
  have h : links d u v [r] := by rw [links,links];exact ⟨b,c⟩
  refine ⟨h,u,v,ne,h,?_⟩
  rintro (_|⟨l,s⟩) z
  · rw [links] at z;exact (ne z).elim
  · rw [metric,metric];simp
theorem legal : (gold p).accepts d := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,?_,by norm_num [d],?_,routes,by decide,poisson,?_⟩
  · intro e;norm_num [d]
  · intro v;norm_num [d]
  · intro ep t a;norm_num [d]
-- On this instance one control block is exactly two seconds. Only
-- even seconds discharge. A switch occupies the first second in yellow,
-- with zero all-red, then turns green at the odd second. All trips have
-- one edge, unit road time, one lane, at most two cars ever generated.
-- Cars from the preceding odd second join the queues before control.
-- Unlimited admission here follows from the two-car physical capacity.
structure Snapshot where
  phase : V → ℕ
  age : V → ℕ
  q : List R
  moving : List R
  finished : ℕ
def start : Snapshot := ⟨fun v => v.val, fun _ => 0, [],[],0⟩
def activeQ (s : Snapshot) := s.q ++ s.moving
def aim (a : Bool) (full : List R) (s : Snapshot) (v : V) : ℕ :=
  if a then (s.phase v+1)%4
  else (turn (if full.count (lane v) < full.count (other v) then other v else lane v)).val
def change (a : Bool) (full : List R) (s : Snapshot) (v : V) :=
  decide (2 ≤ s.age v ∧ aim a full s v ≠ s.phase v)
def serve (a : Bool) (full : List R) (s : Snapshot) (cars : List R) (v : V) :=
  if change a full s v then cars else
  if (turn (lane v)).val=s.phase v then cars.erase (lane v) else
  if (turn (other v)).val=s.phase v then cars.erase (other v) else cars
def order (t : ℕ) : List V :=
  (List.finRange 3).map (fun v => ⟨(t+v.val)%3,Nat.mod_lt _ (by decide)⟩)
def block (e : E) (t : ℕ) (s : Snapshot) (a : Bool) : Snapshot :=
  let q := activeQ s
  let full := q ++ wave e t
  let left := (order t).foldl (serve a full s) q
  ⟨fun v => if change a full s v then aim a full s v else s.phase v,
    fun v => if change a full s v then 1 else s.age v+2,
    left ++ wave e t,wave e (t+1),s.finished + (q.length-left.length)⟩
abbrev Actions := Bool × Bool × Bool × Bool
def s1 (e : E) (a : Bool) := block e 0 start a
def s3 (e : E) (a b : Bool) := block e 2 (s1 e a) b
def s5 (e : E) (a b c : Bool) := block e 4 (s3 e a b) c
def s7 (e : E) (a b c f : Bool) := block e 6 (s5 e a b c) f
def score (e : E) (u : Actions) :=
  (s1 e u.1).q.length + (s3 e u.1 u.2.1).q.length +
  (s5 e u.1 u.2.1 u.2.2.1).q.length + (s7 e u.1 u.2.1 u.2.2.1 u.2.2.2).q.length
def zone (q : List R) (v : V) := q.count (lane v) + q.count (other v)
def classOf (n : ℕ) := if n<5 then 0 else if n<10 then 1 else 2
abbrev View := ℕ × Option V × Option V × ℕ × ℕ × Bool
def observe (s : Snapshot) (previous : Bool) : View :=
  let q := activeQ s
  let f := zone q
  let xs := (List.finRange 3).mergeSort (fun i j => decide (f j<f i ∨ (f j=f i ∧ i.val≤j.val)))
  let top := xs.head?
  let next := xs.tail.head?
  (classOf q.length,top,next,classOf ((top.map f).getD 0),classOf ((next.map f).getD 0),previous)
def memory (log : List View) : Bool :=
  match log with
  | [_,v,_] => decide (v.2.1=some 1)
  | _ => false
def useMemory (e : E) : Actions :=
  let i := observe start false
  let a := memory [i]
  let j := observe (s1 e a) a
  let b := memory [i,j]
  let k := observe (s3 e a b) b
  let c := memory [i,j,k]
  let l := observe (s5 e a b c) c
  (a,b,c,memory [i,j,k,l])
abbrev Restricted := View → List Bool → Bool
def current (x : Restricted) (e : E) : Actions :=
  let a := x (observe start false) []
  let b := x (observe (s1 e a) a) [a]
  let c := x (observe (s3 e a b) b) [a,b]
  (a,b,c,x (observe (s5 e a b c) c) [a,b,c])
set_option maxHeartbeats 1500000
theorem capacity : ∀ e : E, (wave e 0).length=1 ∧ (wave e 5).length=1 ∧
    ∀ t : Fin 8,t.val≠0 → t.val≠5 → wave e t.val=[] := by decide
theorem first : ∀ (e : E) (a : Bool), (s1 e a).q.length = 1 := by decide
theorem forced : ∀ (e : E) (a : Bool), (s3 e a true).q.length = 1 := by decide
theorem blind : ∀ a : Bool, observe (s3 0 a false) false = observe (s3 1 a false) false := by decide
theorem later0 : ∀ a f : Bool, (s7 0 a false true f).q.length=1 := by decide
theorem later1 : ∀ a f : Bool, (s7 1 a false false f).q.length=1 := by decide
theorem readable : useMemory 0=(false,false,false,false) ∧
    useMemory 1=(false,false,true,false) := by decide
theorem successful : score 0 (false,false,false,false)=1 ∧ score 1 (false,false,true,false)=1 := by decide
theorem mandatory (e : E) (u : Actions) : 1 ≤ score e u := by
  unfold score
  rw [first]
  omega
theorem pattern (e : E) (u : Actions) (h : score e u=1) :
    u.2.1=false ∧ u.2.2.1=decide (e=1) := by
  obtain ⟨a,b,c,f⟩ := u
  simp only [score,first] at h
  cases b with
  | true => rw [forced] at h; omega
  | false =>
    refine ⟨rfl,?_⟩
    have two : ∀ e : E,e=0 ∨ e=1 := by decide
    rcases two e with rfl|rfl <;> cases c
    · rfl
    · rw [later0] at h;omega
    · rw [later1] at h;omega
    · rfl
theorem sameThird (x : Restricted) (a : (current x 0).2.1=false) (b : (current x 1).2.1=false) :
    (current x 0).2.2.1=(current x 1).2.2.1 := by
  let j := x (observe start false) []
  change x (observe (s3 0 j (current x 0).2.1) (current x 0).2.1) [j,(current x 0).2.1]=
    x (observe (s3 1 j (current x 1).2.1) (current x 1).2.1) [j,(current x 1).2.1]
  rw [a,b,blind]
theorem lower (x : Restricted) : 3 ≤ score 0 (current x 0) + score 1 (current x 1) := by
  by_contra bad
  have h := mandatory 0 (current x 0)
  have k := mandatory 1 (current x 1)
  have t := pattern 0 (current x 0) (by omega)
  have u := pattern 1 (current x 1) (by omega)
  have q := sameThird x t.1 u.1
  rw [t.2,u.2] at q
  contradiction
def sample (x : E → Actions) := ((score 0 (x 0) + score 1 (x 1):ℕ):ℝ)/8
theorem remember : sample useMemory = 1/4 := by
  unfold sample
  rw [readable.1,readable.2,successful.1,successful.2]
  norm_num
theorem missing (x : Restricted) : 3/8 ≤ sample (current x) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast lower x) (by norm_num)
def safe (n : ℕ) (s : Snapshot) :=
  s.finished + (s.q.length + s.moving.length) = n ∧ n ≤ 2 ∧
  ∀ v : V,s.phase v<4 ∧ s.age v < 10
instance safeDec (n : ℕ) (s : Snapshot) : Decidable (safe n s) := by
  unfold safe;infer_instance
theorem ledger : ∀ (e : E) (a b c f : Bool),
    safe 0 start ∧ safe 1 (s1 e a) ∧ safe 1 (s3 e a b) ∧ safe 2 (s5 e a b c) ∧ safe 2 (s7 e a b c f) := by
  decide
def terminal (e : E) (u : Actions) := s7 e u.1 u.2.1 u.2.2.1 u.2.2.2
theorem finished : ∀ e : E,(terminal e (useMemory e)).finished=2 ∧
    (terminal e (useMemory e)).q=[] ∧ (terminal e (useMemory e)).moving=[] := by decide
end Traffic
open Traffic
theorem effective : (gold p).accepts d ∧ sample useMemory=1/4 ∧
    (∀ e : E,(terminal e (useMemory e)).finished=2) ∧ (∀ x : Restricted, 1/4 < sample (current x)) :=
  ⟨legal,remember,fun e => (finished e).1,fun x => lt_of_lt_of_le (by norm_num) (missing x)⟩
end
#print axioms Traffic.routes
#print axioms Traffic.poisson
#print axioms Traffic.capacity
#print axioms Traffic.ledger
#print axioms Traffic.readable
#print axioms Traffic.successful
#print axioms Traffic.pattern
#print axioms Traffic.sameThird
#print axioms Traffic.lower
#print axioms Traffic.finished
#print axioms Traffic.remember
#print axioms Traffic.missing
#print axioms effective
