import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open Lean in
macro "refisOnline" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "isOnline"
open Lean in
macro "refbetween" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "between"
open Lean in
macro "refcontrols" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "controls"
open Lean in
macro "refnetwork" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "network"
open Lean in
macro "refpenalty" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "penalty"
open Lean in
macro "refcomp" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "comp"
open WholeReference
open scoped BigOperators
variable {p : Parameter}
theorem variant (s : S p) : (if s=none then false else true) = s.isSome := by
  cases s <;> simp
theorem status (s : S p) (f : K p → Bool) :
    Option.elim s true (fun k => f k) = refisOnline f s := by cases s <;> rfl
theorem real_eq (g b v u c y : ℝ) :
    g*(v*v) - g*(c*v*u) - b*(y*v*u) = g*v^2 - v*u*(g*c + b*y) := by ring
theorem reactive_eq (g b v u c y k : ℝ) :
    -(b+k/2)*(v*v)+b*(c*v*u)-g*(y*v*u) = -(b+k/2)*v^2 + v*u*(b*c-g*y) := by ring
theorem v_sq (v : ℝ) : v*v=v^2 := (sq v).symm
abbrev OffG (d : Input p) (x : Plan p) :=
  ∀ g s q, ¬ refisOnline (d.onlineGen g) s = true → x.generation g s q = 0
abbrev OffL (d : Input p) (x : Plan p) :=
  ∀ e s i, ¬ refisOnline (d.onlineLine e) s = true →
    x.flow e i s false = 0 ∧ x.flow e i s true = 0 ∧ x.overload e i s = 0
theorem gEq (d : Input p) (x : Plan p) (h : OffG d x) (n : N p) (s : S p) (q : Bool) (g : G p) :
    (if refisOnline (d.onlineGen g) s = true ∧ d.genBus g = n then x.generation g s q else 0) =
    if d.genBus g = n then x.generation g s q else 0 := by
  by_cases f : refisOnline (d.onlineGen g) s = true
  · simp only [f,true_and]
  · simp [f,h g s q f]
theorem lEq (d : Input p) (x : Plan p) (h : OffL d x) (n : N p) (s : S p)
    (q : Bool) (e : E p) (i : Bool) :
    (if refisOnline (d.onlineLine e) s = true ∧ d.endpoint e i = n then x.flow e i s q else 0) =
    if d.endpoint e i = n then x.flow e i s q else 0 := by
  by_cases f : refisOnline (d.onlineLine e) s = true
  · simp only [f,true_and]
  · cases q <;> simp [f,(h e s i f).1,(h e s i f).2.1]
theorem pull {a b c : Prop} [Decidable a] (h : if a then b else c) (ha : a) : b := (if_pos ha).mp h
theorem drop {a b c : Prop} [Decidable a] (h : if a then b else c) (ha : ¬a) : c := (if_neg ha).mp h
theorem sameRows (p : GParam) (d : Input p) (x : Plan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,status,variant,real_eq,reactive_eq]
  simp only [Real.sqrt_le_iff,v_sq]
  constructor
  · rintro ⟨⟨a,b,c⟩,l,n⟩
    have g : OffG d x := fun i s q h => drop (a i s q) h
    have f : OffL d x := fun e s i h => drop (l e i s) h
    have online (i : G p) (k : K p) (h : d.onlineGen i k = true) := pull (b i k) h
    refine ⟨fun i s => ((n s).2 i).1,fun i s q h => pull (a i s q) h,
      fun i k h => (online i k h).1,fun i k h => (online i k h).2.1,
      fun i k h => (online i k h).2.2.1,fun i k h => (online i k h).2.2.2.1,
      fun i k h => (online i k h).2.2.2.2.1,fun i k h => (online i k h).2.2.2.2.2,
      ?_,fun i s => ((n s).2 i).2.1,?_,f,?_,?_,fun s => (n s).1⟩
    · intro k q
      refine ⟨fun i hi => ⟨g i (some k) q hi,drop (b i k) hi q⟩,?_⟩
      intro i hi
      exact c i k (fun ⟨j,h,hj⟩ => hi ⟨j,hj,h⟩) q
    · intro e s i h
      exact ⟨(pull (l e i s) h).1,(pull (l e i s) h).2.1⟩
    · exact fun e s i h => (pull (l e i s) h).2.2
    · intro i s q
      simp only [gEq d x g,lEq d x f]
      exact ((n s).2 i).2.2 q
  · rintro ⟨a,b,c,f,g,h,i,j,k,m,l,y,z,r,t⟩
    have off : OffG d x := by
      rintro v (_|w) q hw
      · exact False.elim (hw rfl)
      · exact ((k w q).1 v hw).1
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro v s q
      split
      · exact b v s q (by assumption)
      · exact off v s q (by assumption)
    · intro v w
      split <;> rename_i o
      · exact ⟨c v w o,f v w o,g v w o,h v w o,i v w o,j v w o⟩
      · exact fun q => ((k w q).1 v o).2
    · intro v w o q
      exact (k w q).2 v (fun ⟨j',hj,he⟩ => o ⟨j',he,hj⟩)
    · intro e u s
      split <;> rename_i o
      · exact ⟨(l e s u o).1,(l e s u o).2,z e s u o⟩
      · exact y e s u o
    · intro s
      refine ⟨t s,fun v => ⟨a v s,m v s,?_⟩⟩
      intro q
      simpa only [gEq d x off,lEq d x y] using r v s q
theorem perLine (d : Input p) (x : Plan p) (s : S p) (e : E p) :
    (∑ i, if refisOnline (d.onlineLine e) s then d.linePenalty e (x.overload e i s) else 0) =
    if refisOnline (d.onlineLine e) s then ∑ i, d.linePenalty e (x.overload e i s) else 0 := by
  split <;> rename_i h <;> simp [h]
theorem cost (p : GParam) (d : Input p) (x : Plan p) :
    (submitted p).value d x = (gold p).value d x := by
  simp only [submitted,status,perLine,Fintype.sum_option,if_pos rfl,Option.some_ne_none,if_false]
  rw [←Finset.sum_div,←add_assoc]
  rfl
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=submitted p) rfl
  · exact fun d _ x h => ⟨x,(sameRows p d x).mp h,rfl,cost p d x⟩
  · exact fun d _ x h => ⟨x,(sameRows p d x).mpr h,rfl,(cost p d x).symm⟩
end
#print axioms sameRows
#print axioms cost
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check sameRows
#check cost
#check effective
