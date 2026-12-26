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
macro "refsample" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "sample"
open Lean in
macro "refhankel" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "hankel"
open Lean in
macro "reflocalCost" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "localCost"
open Lean in
macro "reflastSpeed" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "lastSpeed"
open Lean in
macro "refspacing" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "spacing"
open Lean in
macro "refpredicted" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "predicted"

open WholeReference
open scoped BigOperators
theorem selector {n : ℕ} (a : Fin n → ℝ) (t : ℕ) :
    (∑ j, if j.val = t then a j else 0) = refsample a t := by
  by_cases h : t < n
  · rw [Finset.sum_eq_single (⟨t,h⟩:Fin n)]
    · change (if t = t then _ else _) = (if e : t < n then a ⟨t,e⟩ else 0)
      rw [if_pos rfl,dif_pos h]
    · exact fun j _ ne => if_neg (fun e => ne (Fin.ext e))
    · simp
  · have ne (j : Fin n) : j.val ≠ t := fun e => h (e ▸ j.isLt)
    change _ = (if e : t < n then a ⟨t,e⟩ else 0)
    simp [ne,h]
theorem lastA (n : ℕ) (a : Fin (n+2) → ℝ) :
    refsample a n = a ⟨n,by omega⟩ := by
  change (if e : n < n+2 then a ⟨n,e⟩ else 0) = _
  rw [dif_pos (by omega)]
theorem lastB (n : ℕ) (a : Fin (n+2) → ℝ) :
    refsample a n.succ = a (Fin.last (n+1)) := by
  change (if e : n.succ < n+2 then a ⟨n.succ,e⟩ else 0) = _
  rw [dif_pos (by omega)]
  rfl

theorem sameRows (p : Parameter) (d : Input p) (x : Plan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,selector,lastA,lastB]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun i => (a i).2.1, fun i hi t => ((a i).2.2 t).1 hi,
      fun i j => congrFun (a i).1.symm j,fun i j e => b i j e.symm,
      fun i t => ⟨((a i).2.2 t).2.1,((a i).2.2 t).2.2.1⟩,
      fun i t => ⟨⟨((a i).2.2 t).2.2.2.1,((a i).2.2 t).2.2.2.2.1⟩,((a i).2.2 t).2.2.2.2.2⟩⟩
  · rintro ⟨a,b,c,g,v,f⟩
    refine ⟨?_,fun i j e => g i j e.symm⟩
    intro i
    refine ⟨(funext (c i)).symm,a i,?_⟩
    intro t
    exact ⟨fun hi => b i hi t,(v i t).1,(v i t).2,(f i t).1.1,(f i t).1.2,(f i t).2⟩

theorem cost (p : Parameter) (d : Input p) (x : Plan p) (h : (gold p).feasible d x) :
    (submitted p).value d x = (gold p).value d x := by
  have w (i : I p) (y : Y p i) :
      y.val = (p.followers i).succ ↔ y = refspacing i :=
    ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  have e (i : I p) (t : F p) := ((h.1 i).2.2 t).2.2.1
  simp only [submitted,selector,w,e]
  rfl
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=submitted p) rfl
  · exact fun d _ x h => ⟨x,(sameRows p d x).mp h,rfl,cost p d x h⟩
  · intro d _ x h
    have e := (sameRows p d x).mpr h
    exact ⟨x,e,rfl,(cost p d x e).symm⟩
end
#print axioms selector
#print axioms sameRows
#print axioms cost
#print axioms effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check selector
#check sameRows
#check cost
#check effective
