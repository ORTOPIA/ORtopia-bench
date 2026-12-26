import Mathlib.Tactic.NormNum.Ineq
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
open WholeReference
namespace Depot51
variable {p : GParam}

def encode (x : Decision p) : GPlan p × (Vehicle p → Node p → ℝ) :=
  (⟨active x.plan,x.plan.handled⟩,x.load)
def val (x : Plan p) (k : Vehicle p) (i j : Node p) : ℕ :=
   if active x k i j then 1 else 0

theorem gate (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (if i ≠ j then val x k i j else 0) = val x k i j := by
  by_cases e : i = j <;> simp [e,val,active]
theorem gateRev (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (if i ≠ j then val x k j i else 0) = val x k j i := by
  by_cases e : i = j <;> simp [e,val,active]
theorem asNat (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (if active x k i j then (1 : ℕ) else 0) = val x k i j := rfl
theorem castEdge (x : Plan p) (k : Vehicle p) (i j : Node p) :
    (val x k i j : ℝ) = edge x k i j := by
  unfold val edge
  split <;> norm_num
theorem costGate (x : Plan p) (k : Vehicle p) (i j : Node p) (c : ℝ) :
    (if i ≠ j then c * edge x k i j else 0) = c * edge x k i j := by
  by_cases e : i = j <;> simp [e,edge,active]

theorem cut (x : Plan p) (k : Vehicle p) (s : Finset (Node p)) :
    (∑ i, ∑ j, if i ≠ j ∧ i ∈ s ∧ j ∈ s then val x k i j else 0) =
       ∑ i ∈ s, ∑ j ∈ s, val x k i j := by
  have point (i j : Node p) :
      (if i ≠ j ∧ i ∈ s ∧ j ∈ s then val x k i j else 0) =
      if i ∈ s then if j ∈ s then val x k i j else 0 else 0 := by
    by_cases e : i = j
    · subst j; simp [val,active]
    · by_cases h : i ∈ s <;> simp [e,h]
  have sub (f : Node p → ℕ) : (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
    rw [← Finset.sum_filter]
    simp
  rw [← sub (fun i => ∑ j ∈ s, val x k i j)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [point]
  by_cases h : i ∈ s
  · simp only [h,if_true]
    exact sub (fun j => val x k i j)
  · simp [h]

theorem cust (i : Node p) : i ≠ 0 ∧ i ≠ 1 ↔ 2 ≤ i.val := by
  have hh : (1 : Node p).val = 1 := by simp [Fin.val_one]
  have hz : (0 : Node p).val = 0 := rfl
  have zero : i = 0 ↔ i.val = 0 := ⟨fun e => e ▸ hz,fun e => Fin.ext (e.trans hz.symm)⟩
  have one : i = 1 ↔ i.val = 1 := ⟨fun e => e ▸ hh,fun e => Fin.ext (e.trans hh.symm)⟩
  simp only [ne_eq,zero,one]
  omega

theorem ss (p : GParam) : start p = 0 := rfl
theorem ff (p : GParam) : finish p = 1 := by apply Fin.ext; simp [finish,Fin.val_one]

theorem same (p : GParam) (d : GInput p) (x : Decision p) :
    (gold p).feasible d x ↔ (submitted p).feasible d (encode x) := by
  simp only [gold,WholeReference.model,feasible,outFlow,inFlow,ss,ff,submitted,encode,
    asNat,gate,gateRev,cust,castEdge,costGate,cut,Nat.cast_sum]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,t,u⟩
    refine ⟨?_,?_,?_,c,u,?_,?_,g,?_,?_,h,?_⟩
    · intro k i; simp [val,active]
    · intro k
      apply (Nat.cast_injective (R := ℝ))
      simp only [Nat.cast_sum,castEdge]
      exact (show
        (∑ j, edge x.plan k 0 j) = ∑ j, edge x.plan k j 1 from a k)
    · intro k i
      apply (Nat.cast_injective (R := ℝ))
      simp only [Nat.cast_sum,castEdge]
      exact b k i
    · rintro k i ⟨hi,pick⟩
      simpa only [pick, if_true] using e k i hi
    · rintro k i ⟨hi,pick⟩
      have v := e k i hi
      rw [if_neg pick] at v
      exact v.symm
    · rintro k i j ⟨hne,hj,pick⟩
      have v := f k i j hne hj
      rw [if_pos pick] at v
      linarith only [v]
    · rintro k i j ⟨hne,hj,pick⟩
      have v := f k i j hne hj
      rw [if_neg pick] at v
      linarith only [v]
    · rintro k s ⟨hs,hc⟩
      apply (Nat.cast_le (α := ℝ)).mp
      simp only [Nat.cast_sum,castEdge,Nat.cast_sub (show 1 ≤ s.card by omega),Nat.cast_one]
      exact t k s hs hc
  · rintro ⟨_,a,b,c,u,i1,i2,g,j1,j2,h,t⟩
    refine ⟨?_,?_,c,?_,?_,g,h,?_,u⟩
    · intro k
      have z := congrArg (fun n : ℕ => (n:ℝ)) (a k)
      simpa only [Nat.cast_sum,castEdge] using z
    · intro k i
      have z := congrArg (fun n : ℕ => (n:ℝ)) (b k i)
      simpa only [Nat.cast_sum,castEdge] using z
    · intro k i hi
      split
      · next e => exact i1 k i ⟨hi,e⟩
      · next e => exact (i2 k i ⟨hi,e⟩).symm
    · intro k i j hn hj
      split
      · next e => linarith only [j1 k i j ⟨hn,hj,e⟩]
      · next e => linarith only [j2 k i j ⟨hn,hj,e⟩]
    · intro k s hs hc
      have z := (Nat.cast_le (α := ℝ)).mpr (t k s ⟨hs,hc⟩)
      simpa only [Nat.cast_sum,castEdge,Nat.cast_sub (show 1 ≤ s.card by omega),Nat.cast_one] using z

theorem pay (p : GParam) (d : GInput p) (x : Decision p) :
    (submitted p).value d (encode x) = (gold p).value d x := by
  simp only [gold,WholeReference.model,submitted,encode,asNat,castEdge,costGate]

theorem recode (p : GParam) (d : GInput p) (x : (submitted p).Raw d) (h : (submitted p).feasible d x) :
    encode (p:=p) ⟨x.1,x.2⟩ = x := by
  have diag := h.1
  have hactive : active x.1 = x.1.usesArc := by
    funext k i j
    by_cases e : i = j
    · subst j
      have q := diag k i
      cases a : x.1.usesArc k i i <;> simp [active,a] at q ⊢
    · simp [active,e]
  unfold encode
  dsimp only
  rw [hactive]
  rfl

end Depot51
open Depot51
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨encode x,(same p d x).mp h,rfl,pay p d x⟩
  · intro d _ y h
    let x : Decision p := ⟨y.1,y.2⟩
    have z : encode x = y := recode p d y h
    refine ⟨x,(same p d x).mpr ?_,?_,?_⟩
    · rw [z]; exact h
    · exact congrArg Prod.fst z
    · rw [← pay p d x,z]
end
#print axioms effective

theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := effective p
#print axioms reviewedBoth

#check reviewedBoth

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := reviewedBoth
#print axioms R13exact
#check R13exact
#check effective
#check reviewedBoth
