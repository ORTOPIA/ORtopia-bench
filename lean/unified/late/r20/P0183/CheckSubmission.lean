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
open scoped BigOperators
set_option maxHeartbeats 4400000
namespace Supply
-- The eliminated band variables w are declared nonnegative in the submitted domain.
def bands {p : GParam} (d : GInput p) (x : GPlan p) :=
  ∀ i j, 0 ≤ weight d x i j ces ∧ 0 ≤ weight d x i j ltl ∧ 0 ≤ emptyWeight d x i j ltl
def manuscript (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with feasible := fun d x => (submitted p).feasible d x ∧ bands d x}
theorem physical {p : GParam} (d : GInput p) (hd : (gold p).accepts d)
    (coefficients : ∀ i, 0 ≤ d.density i ∧ 0 ≤ d.emptyFactor i ∧ 0 ≤ d.emptyDensity i)
    (x : GPlan p) (h : (submitted p).feasible d x) : bands d x := by
  intro i j
  have q := fun m => (h.2.2.2.2.1 i j m).1.1
  have u := (hd.2.2.2 i).1.le
  obtain ⟨a,b,c⟩ := coefficients i
  exact ⟨mul_nonneg (mul_nonneg a u) (q ces),mul_nonneg (mul_nonneg a u) (q ltl),
    mul_nonneg (mul_nonneg (mul_nonneg b c) u) (q ltl)⟩
theorem minimum (m : Mode) (z t w : ℝ) :
    z*(if m.val=2 then 1/t else w) = (if m=ltl then z/t else w*z) := by
  have eq : m.val=2 ↔ m=ltl := ⟨fun h => Fin.ext h,by intro h;rw [h];rfl⟩
  simp only [eq]
  split <;> ring
theorem bound (f : Mode) {p : GParam} (x : GPlan p) (i : Supplier p)
    (ok : 1 ≤ ∑ j, bit (x.dispatch i j (x.mode i))) :
    (if x.mode i = f then 1 else 0) ≤ ∑ j, bit (x.dispatch i j f) := by
  split
  · subst f;exact ok
  · apply Finset.sum_nonneg
    intro j _
    unfold bit
    split <;> norm_num
theorem rows {p : GParam} (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (manuscript p).feasible d x := by
  simp only [gold,WholeReference.model,feasible,supplierOk,shipping,manuscript,submitted,bands,
    days,weight,emptyWeight,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    not_lt,ge_iff_le,minimum]
  have minimum_rev (m : Mode) (z t w : ℝ) :
      (if m.val=2 then 1/t else w)*z = (if m=ltl then z/t else w*z) := by
    rw [mul_comm];exact minimum m z t w
  simp only [mul_assoc,mul_comm,mul_left_comm]
  constructor
  · rintro ⟨sh,sup,gate,store,part⟩
    refine ⟨⟨fun i => (sup i).1,fun i j => ((sup i).2.2.1 j).2.1,
      fun i j => ⟨(sup i).2.1,((sup i).2.2.1 j).1,((sup i).2.2.1 j).2.2.1⟩,fun i j => (sh i j).1,
      ?_,?_,fun i j m => ((sh i j).2.1 m).2.2.2,fun i => (sup i).2.2.2.1,
      fun i => (sup i).2.2.2.2.1,fun i => (sup i).2.2.2.2.2.1,?_,
      fun i => (sup i).2.2.2.2.2.2.1,fun i j => ((sup i).2.2.1 j).2.2.2,gate,
      fun j h => store h j,?_,?_,?_,part,?_⟩,?_⟩
    · intro i j m
      obtain ⟨a,b,c,_⟩ := (sh i j).2.1 m
      exact ⟨⟨a,b⟩,fun u => (c u).symm⟩
    · exact fun i m => bound m x i (sup i).2.2.2.2.2.2.2.2.2
    · intro i
      obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := sup i
      exact ⟨a,b⟩
    · intro i j
      obtain ⟨_,_,a,b,_⟩ := sh i j
      exact ⟨a,b⟩
    · intro i j
      obtain ⟨_,_,_,_,a,b,_⟩ := sh i j
      exact ⟨a,b⟩
    · intro i j
      obtain ⟨_,_,_,_,_,_,a,b,_⟩ := sh i j
      exact ⟨a,b⟩
    · intro i j
      obtain ⟨_,_,_,_,_,_,_,_,a,b,c,e,f,g,_⟩ := sh i j
      exact ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩
    · intro i j
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rest⟩ := sh i j
      exact rest
  · rintro ⟨⟨total,cover,stock,unique,mode,used,low,rep,limit,splitH,half,freq,delivery,gate,storage,full,empty,cap,part,ranges⟩,pos⟩
    refine ⟨?_,?_,gate,fun h j => storage j h,part⟩
    · intro i j
      obtain ⟨⟨a,b⟩,⟨c,e⟩,f,g⟩ := ranges i j
      exact ⟨unique i j,fun m => ⟨(mode i j m).1.1,(mode i j m).1.2,fun h => ((mode i j m).2 h).symm,low i j m⟩,
        (full i j).1,(full i j).2,(empty i j).1,(empty i j).2,(cap i j).1,(cap i j).2,
        a,b,c,e,f,g,pos i j⟩
    · intro i
      have first : Day p := ⟨0,by omega⟩
      refine ⟨total i,(stock i first).1,fun j => ⟨(stock i j).2.1,cover i j,(stock i j).2.2,delivery i j⟩,
        rep i,limit i,splitH i,freq i,(half i).1,(half i).2,?_⟩
      simpa only [ite_true,bit] using used i (x.mode i)
end Supply
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (Supply.manuscript p) := by
  intro p
  have cost (d : GInput p) (x : GPlan p) : (gold p).value d x = (Supply.manuscript p).value d x := by
    simp only [gold,WholeReference.model,objective,days,weight,emptyWeight,bit,Supply.manuscript,submitted,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_assoc]
    <;> rfl
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨x,(Supply.rows d x).mp h,rfl,(cost d x).symm⟩
  · exact fun d _ x h => ⟨x,(Supply.rows d x).mpr h,rfl,cost d x⟩
end
#print axioms Supply.physical
#print axioms Supply.rows
#print axioms fullClaim

#check Supply.physical
#check Supply.rows
#check fullClaim

theorem R20Graph (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  refine ⟨rfl,?_⟩
  intro d hd x v
  have e := (fullClaim p).2 d hd x v
  refine e.trans ?_
  constructor
  · rintro ⟨y,hy,ho,hv⟩
    exact ⟨y,hy.1,ho,hv⟩
  · rintro ⟨y,hy,ho,hv⟩
    have density : ∀ i, 0 ≤ d.density i ∧ 0 ≤ d.emptyFactor i ∧ 0 ≤ d.emptyDensity i := by
      intro i
      obtain ⟨_,_,a,b,c,_⟩ := hd.2.2.2 i
      exact ⟨a.le,b.le,c.le⟩
    exact ⟨y,⟨hy,Supply.physical d hd density y hy⟩,ho,hv⟩
#check R20Graph
#print axioms R20Graph
