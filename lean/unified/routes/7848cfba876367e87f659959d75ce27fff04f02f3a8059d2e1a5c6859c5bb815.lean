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
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
open WholeReference
open private WholeReference.vertices WholeReference.graph WholeReference.adjacent from WholeReference
open P0435
namespace Color
variable {T U : Type} {p : GParam}
theorem map (l : List U) (f : T → ℤ) (g : U → T) :
    sumI f (l.map g) = sumI (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i rest ih => simp only [List.map_cons,sumI,ih]

theorem filtered (l : List T) (g : T → Bool) (f : T → ℤ) :
    sumI f (l.filter g) = sumI (fun i => if g i then f i else 0) l := by
  induction l with
  | nil => rfl
  | cons i rest ih => cases h : g i <;> simp [List.filter_cons,h,sumI,ih]

theorem size (l : List T) (g : T → Bool) :
    sizeI (l.filter g) = sumI (fun i => if g i then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    cases h : g i <;> simp [List.filter_cons,h,sumI,← ih,sizeI,add_comm]

theorem vSum {n : Nat} (f : Fin n → ℤ) :
    sumI f (WholeReference.vertices n) = ∑ i : Fin n, f i := by
  induction n with
  | zero => change (0:ℤ) = _; simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change f 0 + sumI f ((WholeReference.vertices n).map Fin.succ) = _
    rw [map,ih]

theorem vSize (n : Nat) : sizeI (WholeReference.vertices n) = (n:ℤ) := by
  have e : (WholeReference.vertices n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (0 :: (WholeReference.vertices n).map Fin.succ).length = n + 1
      simp [ih]
  simp [sizeI,e]

theorem eSum [DecidableEq T] {l : List T} (h : l.Nodup) (f : T → ℤ) :
    sumI f l = ∑ e ∈ l.toFinset, f e := by
  induction l with
  | nil => simp [sumI]
  | cons a l ih =>
    have u := List.nodup_cons.mp h
    rw [sumI,ih u.2,List.toFinset_cons,Finset.sum_insert (by simpa using u.1)]

theorem sameEdge (a c t : Bool) : refEdge a c t ↔ (t = true → b a = b c) := by
  cases a <;> cases c <;> cases t <;> norm_num [refEdge,b]

theorem objective (d : GInput p) (x : GPlan p) (nd : d.edges.Nodup) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,WholeReference.model,refValue,WholeReference.graph,submitted]
  exact eSum nd _

theorem constraints (d : GInput p) (x : GPlan p) (nd : d.edges.Nodup) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [gold,WholeReference.model,reference,global,localAdjacent,WholeReference.graph,submitted]
  simp only [size,filtered,vSize,vSum,eSum nd,disjoint_conversion,sameEdge,WholeReference.adjacent,
    decide_eq_true_eq,List.mem_toFinset,inside,Bool.and_eq_true,cut,bne_iff_ne,ge_iff_le,gt_iff_lt]
  constructor
  · rintro ⟨⟨sel,bd,colors,ret,forest,excluded⟩,adj,disj,side⟩
    refine ⟨⟨sel,bd⟩,fun i => ⟨disj i,(adj i).1⟩,?_,colors,ret,forest,side,?_⟩
    · intro i pos
      simpa only [mul_comm] using (adj i).2 pos
    · intro w
      have h := excluded w
      cases e : d.connectivity w <;> simp only [e] at h ⊢ <;> exact h
  · rintro ⟨⟨sel,bd⟩,adj,mean,colors,ret,forest,side,excluded⟩
    refine ⟨⟨sel,bd,colors,ret,forest,?_⟩,?_,fun i => (adj i).1,side⟩
    · intro w
      have h := excluded w
      cases e : d.connectivity w <;> simp only [e] at h ⊢ <;> exact h
    · intro i
      exact ⟨(adj i).2,fun pos => by simpa only [mul_comm] using mean i pos⟩
theorem realEdges (d : GInput p) (x : GPlan p) (e : Edge p) (h : e ∈ d.edges) :
    ((gold p).observe d x).retained e = ((submitted p).observe d x).retained e := by
  simp [gold,WholeReference.model,submitted,h]
end Color

theorem samePlans (p : GParam) (d : GInput p) (h : (gold p).accepts d) (x : GPlan p) :
    ((gold p).feasible d x ↔ (submitted p).feasible d x) ∧
    (gold p).value d x = (submitted p).value d x ∧
    ((gold p).observe d x).selected = ((submitted p).observe d x).selected ∧
    ((gold p).observe d x).boundary = ((submitted p).observe d x).boundary ∧
    ∀ e ∈ d.edges, ((gold p).observe d x).retained e = ((submitted p).observe d x).retained e :=
  ⟨Color.constraints d x h.1,Color.objective d x h.1,rfl,rfl,Color.realEdges d x⟩

/-- Project the storage array onto the actual edges E. The submitted
    and reference decisions on V, V, E are unchanged. -/
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p)
    { submitted p with observe := fun d x =>
      {x with retained := fun e => decide (e ∈ d.edges) && x.retained e} } := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x g
    exact ⟨x,(Color.constraints d x h.1).mp g,rfl,(Color.objective d x h.1).symm⟩
  · intro d h x g
    exact ⟨x,(Color.constraints d x h.1).mpr g,rfl,Color.objective d x h.1⟩
end
#print axioms Color.objective
#print axioms Color.constraints
#print axioms samePlans
#print axioms effective


#check effective

#check Color.objective
#check Color.constraints
#check samePlans
#check effective
