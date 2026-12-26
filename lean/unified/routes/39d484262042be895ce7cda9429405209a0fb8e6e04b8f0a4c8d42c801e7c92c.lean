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
macro "refbit" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "SelectedFreight") "bit"
open Lean in
macro "refcovers" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "SelectedFreight") "covers"
open Lean in
macro "refalternative" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "SelectedFreight") "alternative"
open Lean in
macro "refoperatorCargo" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "SelectedFreight") "operatorCargo"
open SelectedFreight
open scoped BigOperators
variable {p : Parameter}
theorem vertex (d : Input p) (hd : (gold p).accepts d) (s : S p) (n : N p) :
    (∃ l, d.origin (d.leg s l) = n ∨ d.dest (d.leg s l) = n) ↔
    (∃ l, d.origin (d.leg s l) = n) := by
  constructor
  · rintro ⟨l,h|h⟩
    · exact ⟨l,h⟩
    · let next : L p s := ⟨(l.val+1) % p.legs s, Nat.mod_lt _ (hd.2.2.2 s).1⟩
      exact ⟨next,((hd.2.2.2 s).2.1 l next rfl).symm.trans h⟩
  · rintro ⟨l,h⟩
    exact ⟨l,Or.inl h⟩
theorem fleet (d : Input p) (x : Plan p) (k : K p) :
    (∑ s, (x.vehicles s k : ℝ)) ≤ (d.available k:ℝ) ↔ (∑ s, x.vehicles s k) ≤ d.available k := by
  rw [← Nat.cast_sum, Nat.cast_le]
theorem limit (n : ℕ) : (n:ℝ) ≤ 35 ↔ n ≤ 35 := by exact_mod_cast Iff.rfl
theorem route (d : Input p) (a : A p) (s : S p) :
    d.demand a * (∑ l, if d.uses s a l then (1:ℝ) else 0) =
      ∑ l, refbit (d.uses s a l) * d.demand a := by
  rw [mul_comm, Finset.sum_mul]; rfl
theorem payload (d : Input p) (x : Plan p) (s : S p) (k : K p) (l : L p s) (a : A p) :
    x.cargo a s k * (if d.uses s a l then (1:ℝ) else 0) =
    refbit (d.uses s a l) * x.cargo a s k := mul_comm _ _
theorem sameRows (d : Input p) (hd : (gold p).accepts d) (x : Plan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,vertex d hd, fleet, limit, route, payload,ge_iff_le,sub_nonneg,and_assoc]
  constructor
  · rintro ⟨f,b,a⟩
    exact ⟨f,fun s k => ⟨(b s k).1,(b s k).2.1⟩,fun s k => (b s k).2.2.1,
      fun j => ⟨(a j).2.2.2.1,(a j).2.2.1⟩,
      fun j s k => ⟨((a j).2.2.2.2.2 s k).1,((a j).2.2.2.2.2 s k).2.1⟩,
      fun s k => (b s k).2.2.2, fun j s k => ((a j).2.2.2.2.2 s k).2.2,
      fun j => ⟨(a j).1,(a j).2.1,(a j).2.2.2.2.1 none⟩,fun j h => (a j).2.2.2.2.1 (some h)⟩
  · rintro ⟨f,b,c,r,w,z,y,g,t⟩
    exact ⟨f,fun s k => ⟨(b s k).1,(b s k).2,c s k,z s k⟩,
      fun a => ⟨(g a).1,(g a).2.1,(r a).2,(r a).1,
        (fun h => by cases h with
          | none => exact (g a).2.2
          | some j => exact t a j),
        fun s k => ⟨(w a s k).1,(w a s k).2,y a s k⟩⟩⟩
theorem scalar (a b : ℝ) : (-a)/b = (-1 / b) * a := by ring
theorem cost (d : Input p) (hd : (gold p).accepts d) (x : Plan p) :
    (submitted p).value d x = (gold p).value d x := by
  simp only [submitted, vertex d hd,gold,WholeReference.model,SelectedFreight.model]
  rw [← Finset.mul_sum]
  congr 2
  exact scalar _ _
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=submitted p) rfl
  · exact fun d hd x h => ⟨x,(sameRows d hd x).mp h,rfl,cost d hd x⟩
  · exact fun d hd x h => ⟨x,(sameRows d hd x).mpr h,rfl,(cost d hd x).symm⟩
end
#print axioms vertex
#print axioms sameRows
#print axioms cost
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check vertex
#check sameRows
#check cost
#check effective
