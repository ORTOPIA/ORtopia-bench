import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace TerminalFlow
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
variable {p : Parameter}

-- The manuscript only defines external flows at entries and exits.
def decode (d : Input p) (x : Plan p) : Plan p :=
  {x with nomination := fun i => if d.kind i = .internal then 0 else x.nomination i}

theorem retain (d : Input p) (x : Plan p) :
    (decode d x).pressure = x.pressure ∧ (decode d x).flow = x.flow ∧
    (∀ i, d.kind i ≠ .internal → (decode d x).nomination i = x.nomination i) ∧
    (∀ i, d.kind i = .internal → (decode d x).nomination i = 0) :=
  ⟨rfl,rfl,fun i h => if_neg h,fun i h => if_pos h⟩

theorem closed (d : Input p) (x : Plan p) (h : feasible d x) :
    decode d x = x := by
  suffices (fun i => if d.kind i = .internal then (0:ℝ) else x.nomination i) = x.nomination by
    dsimp only [decode]
    rw [this]
  funext i
  split
  · rename_i he
    have a := h.2.1 i
    rw [if_pos he] at a
    exact a.symm
  · rfl

-- A cost callback receives all pressure, terminal nomination and flow values.
-- The extension to an internal nomination is zero, as on every reference plan.
def encode (d : Input p) : Input p :=
  {d with component := fun i x => d.component i (decode d x)}

def Physical (d : Input p) : Prop :=
  ∀ i (x y : Plan p), x.pressure = y.pressure → x.flow = y.flow →
    (∀ j, d.kind j ≠ .internal → x.nomination j = y.nomination j) →
    d.component i x = d.component i y

theorem unchanged (d : Input p) (h : Physical d) : encode d = d := by
  have e : (fun i x => d.component i (decode d x)) = d.component :=
    funext fun i => funext fun x => h i _ _ rfl rfl (retain d x).2.2.1
  dsimp only [encode]
  rw [e]

theorem project (d : Input p) (x : (submitted p).Raw d) (h : (submitted p).feasible d x) :
    feasible d (decode d x.1) := by
  obtain ⟨press,bounds,flow,bal,magnitude,pipe,resistor⟩ := h
  refine ⟨press,?_,?_,flow,?_,?_⟩
  · intro i
    dsimp only [decode]
    by_cases hi : d.kind i = .internal
    · simp [hi]
    · simp only [if_neg hi]
      exact bounds i hi
  · intro i
    dsimp only [decode]
    rw [bal]
    cases he : d.kind i <;> simp
  · intro a ha
    have r := pipe a ha
    obtain ⟨_,f,s⟩ := magnitude a (.inl ha)
    rw [s,f] at r
    simp only [decode,pow_two,signedSquare]
    exact r
  · intro a ha
    obtain ⟨dif,_,m,r,e⟩ := resistor a ha
    obtain ⟨_,f,s⟩ := magnitude a (.inr ha)
    rw [r,m,dif,s,f] at e
    simp only [decode,pow_two,signedSquare]
    exact e

def lift (d : Input p) (x : Plan p) : (submitted p).Raw d :=
  let diff := fun a => x.pressure (d.tail a) - x.pressure (d.head a)
  (x,fun a => |x.flow a|,fun a => signedSquare (x.flow a),diff,
    fun a => |diff a|,fun a => signedSquare (diff a))

theorem recover (d : Input p) (x : Plan p) (h : feasible d x) :
    (submitted p).feasible d (lift d x) := by
  obtain ⟨press,bounds,bal,flow,pipe,resistor⟩ := h
  dsimp only [lift,submitted]
  refine ⟨press,?_,flow,?_,fun a _ => ⟨abs_nonneg _,rfl,rfl⟩,?_,?_⟩
  · intro i hi
    have r := bounds i
    rw [if_neg hi] at r
    exact r
  · intro i
    rw [bal]
    have b := bounds i
    cases he : d.kind i <;> simp [he] at b ⊢
    exact b
  · intro a ha
    simpa only [pow_two] using pipe a ha
  · intro a ha
    refine ⟨rfl,abs_nonneg _,rfl,rfl,?_⟩
    simpa only [pow_two] using resistor a ha

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ Physical d}

def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => decode d x.1}

theorem cost (d : Input p) (x : (submitted p).Raw d) :
    (candGraph p).value d x = (submitted p).value d x := rfl

theorem submittedCost (d : Input p) (x : (submitted p).Raw d) (h : Physical d) :
    (submitted p).value d x = (model p).value d (decode d x.1) := by
  change (∑ i, d.component i x.1) = ∑ i, d.component i (decode d x.1)
  exact Finset.sum_congr rfl fun i _ => (h i (decode d x.1) x.1 rfl rfl (retain d x.1).2.2.1).symm

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨lift d x,recover d x hx,closed d x hx,rfl⟩
  · intro d ok x hx
    exact ⟨decode d x.1,project d x hx,rfl,(submittedCost d x ok.2).symm⟩

theorem pointwise (d : Input p) (physical : Physical d) (plan : Plan p) (value : Value p) :
    Reachable (model p) d plan value ↔ Reachable (candGraph p) d plan value :=
  (operational p).2 d ⟨trivial,physical⟩ plan value

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1⟩
  let d : Input p := ⟨fun _ => .internal,fun _ => 0,fun _ => 0,fun _ => true,fun _ => true,
    fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,fun _ _ => 0⟩
  let x : Plan p := ⟨fun _ => 1,fun _ => 1,fun _ => 0⟩
  refine candOnly (a := model p) (b := submitted p) d (lift d x) trivial ?_ ?_ (h p)
  · dsimp only [lift,submitted,p,d,x]
    norm_num [signedSquare,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have hn := hy.2.1 0
    norm_num [d,x] at hn
end
end TerminalFlow
#print axioms TerminalFlow.retain
#print axioms TerminalFlow.closed
#print axioms TerminalFlow.unchanged
#print axioms TerminalFlow.recover
#print axioms TerminalFlow.project
#print axioms TerminalFlow.cost
#print axioms TerminalFlow.submittedCost
#print axioms TerminalFlow.operational
#print axioms TerminalFlow.pointwise
#print axioms TerminalFlow.separation
