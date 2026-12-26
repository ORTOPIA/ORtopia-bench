import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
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
-- import Mathlib.Analysis.SpecialFunctions.Log.Basic
-- import Mathlib.Tactic.FinCases
open Lean in
macro "reflogPos" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "logPos"
open Lean in
macro "refbloodFloor" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "bloodFloor"
open Lean in
macro "refbit" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "bit"
open Lean in
macro "refschedule" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "schedule"
open Lean in
macro "refblood" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "blood"
open Lean in
macro "refdrugDynamics" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "drugDynamics"
open WholeReference
open scoped BigOperators
namespace Equiv437
variable {p : Parameter}
def pad (d : Input p) (x : Plan p) : Plan p := { x with
  whiteLevel := fun t g => if d.delay ≤ t.val ∧ t.val < p.steps then x.whiteLevel t g else false
  exposure := fun a t => if d.delay ≤ t.val ∧ t.val < p.steps then x.exposure a t else 0
  selectedConcentration := fun a t g => if d.delay ≤ t.val ∧ t.val < p.steps then
      x.selectedConcentration a t g else 0
  pillOne := fun t => if d.meal t then x.pillOne t else 0 }
theorem expLog {u : ℝ} (h : 0 < u) : Real.exp (reflogPos u) = u :=
  Function.invFun_eq ⟨Real.log u, Real.exp_log h⟩
theorem surgery {a b c m z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (r : Bool) : z ≤ reflogPos a + reflogPos (b/c) + reflogPos m * (1-refbit r) ↔
    Real.exp z ≤ a*b/c*(if r then 1 else m) := by
  rw [← Real.exp_le_exp, Real.exp_add,Real.exp_add,expLog ha,expLog (div_pos hb hc),
    ←mul_div_assoc]
  cases r
  · change _ * Real.exp (_ * (1-(0:ℝ))) ≥ _ ↔ _ ≤ _ * m
    rw [sub_zero,mul_one,expLog hm]
  · change _ ≤ _ * Real.exp (_ * (1-(1:ℝ))) ↔ _ ≤ _ * 1
    rw [sub_self,mul_zero,Real.exp_zero]
theorem floor (d : Input p) :
    min (d.threshold true/d.fraction true) (d.threshold false/d.fraction false) =
    refbloodFloor d := min_comm _ _
theorem step (t u : T p) (h : t.val+1 = u.val) :
    ∃ i : Fin p.steps, t = i.castSucc ∧ u = i.succ :=
  ⟨⟨t.val,by omega⟩,rfl,Fin.ext h.symm⟩
theorem legal (d : Input p) (hd : (gold p).accepts d) (q : Q p) (k : K p) :
    0 < d.surgerySize ∧ 0 < d.initial q k ∧ 0 < ∑ v, d.initial v k ∧
      0 < d.surgeryAsymptotic q ∧ 0 < d.asymptotic q k := by
  obtain ⟨_,_,_,_,_,_,_,s,_,_,_,_,_,_,_,_,h,_⟩ := hd
  exact ⟨s,((h q).2 k).1, Finset.sum_pos (fun v _ => ((h v).2 k).1)
    ⟨q,Finset.mem_univ _⟩,(h q).1,((h q).2 k).2⟩
theorem center {w f s x : ℝ} :
    |w-f-x| ≤ s/2 ↔ (-s/2 ≤ w-(f+x) ∧ w-(f+x) ≤ s/2) := by
  rw [abs_le,sub_sub,neg_div]
theorem fwd (d : Input p) (hd : (gold p).accepts d) (x : Plan p)
    (h : (gold p).feasible d x) : (submitted p).feasible d x := by
  obtain ⟨⟨e,f,g,c⟩,⟨w,t,u,v⟩,r,s,k⟩ := h
  have helper {r v w : Prop} [Decidable r] (z : if r then v else w) (h : r) : v :=
    (if_pos h).mp z
  have act (i : T p) (hi : d.delay ≤ i.val ∧ i.val < p.steps) := helper (u i) hi
  simp only [submitted,floor, center, mul_assoc (-_),ge_iff_le]
  refine ⟨fun a => (e a).1,?_,?_,?_,?_,?_,?_,c,w,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,k⟩
  · intro a i
    rw [f i.castSucc i.succ rfl a]; ring
  · intro a i
    obtain ⟨b,y,z,_⟩ := (e a).2 i
    exact ⟨b,y,z⟩
  · exact fun a i => ((e a).2 i).2.2.2
  · intro q j
    rw [(g q j).1, expLog (legal d hd q j).2.1]
  · intro q j i
    refine ⟨_,expLog (legal d hd q j).2.2.2.2,?_⟩
    simpa only [mul_assoc] using (g q j).2.2 i.castSucc i.succ rfl
  · intro q j
    obtain ⟨a,b,y,z,_⟩ := legal d hd q j
    exact (surgery a b y z _).mp (g q j).2.1
  · exact fun i => ⟨(t i).2.1,(t i).2.2.1,(t i).1⟩
  · intro b i
    obtain ⟨l,m,n⟩ := (t i).2.2.2 b
    exact ⟨n,m,l⟩
  · exact fun i => v i.castSucc i.succ rfl
  · exact fun i hi => (act i hi).1
  · exact fun i hi => (act i hi).2.1
  · intro a i j z hz
    obtain ⟨l,m,n⟩ := ((act i hz.1).2.2 a).2 j
    exact ⟨l,m,n z hz.2⟩
  · exact fun a i hi => ((act i hi).2.2 a).1
  · exact fun a => (r a).1
  · intro a m ha
    have eq : a ≠ 1 := fun h => ha (congrArg Fin.val h)
    simpa only [if_neg eq,mul_one] using (r a).2 m
  · intro a i h
    have h' := s i
    rw [if_neg h.2] at h'
    fin_cases a
    · exact h'.1
    · exact False.elim (h.1 rfl)
    · exact h'.2.2
  · intro i hi
    have h' := s i
    rw [if_pos hi] at h'
    exact h'
  · intro m
    simpa only [if_pos rfl] using (r 1).2 m

theorem bwd (d : Input p) (hd : (gold p).accepts d) (x : Plan p)
    (h : (submitted p).feasible d x) : (gold p).feasible d (pad d x) := by
  simp only [submitted,floor, center, mul_assoc (-_),ge_iff_le] at h
  obtain ⟨e,f,g,c,w,t,u,v,b,a,l,m,n,y,z,r,s,k,i,j,o,pd⟩ := h
  refine ⟨⟨?_,?_,?_,v⟩,⟨b,?_,?_,?_⟩,?_,?_,pd⟩
  · intro a'
    refine ⟨e a',fun t' => ⟨(g a' t').1,(g a' t').2.1,(g a' t').2.2,c a' t'⟩⟩
  · intro i' j' h' a'
    obtain ⟨q,rfl,rfl⟩ := step i' j' h'
    simp only [pad,f a' q]
    ring
  · intro q z'
    obtain ⟨hs,hi,hm,hr,hk⟩ := legal d hd q z'
    refine ⟨Real.exp_injective ((w q z').trans (expLog hi).symm),
        (surgery hs hi hm hr _).mpr (u q z'),?_⟩
    intro i' j' h'
    obtain ⟨q',rfl,rfl⟩ := step i' j' h'
    obtain ⟨x',e',f'⟩ := t q z' q'
    rw [Real.exp_injective (e'.trans (expLog hk).symm)] at f'
    simpa only [pad,mul_assoc] using f'
  · intro i'
    exact ⟨(a i').2.2,(a i').1,(a i').2.1,fun j' =>
      ⟨(l j' i').2.2,(l j' i').2.1,(l j' i').1⟩⟩
  · intro i'
    by_cases h' : d.delay ≤ i'.val ∧ i'.val < p.steps
    · simp only [if_pos h',pad]
      refine ⟨n i' h',y i' h',fun a' => ⟨r a' i' h',?_⟩⟩
      intro g'
      let prev : T p := ⟨i'.val-d.delay,by omega⟩
      have hp : prev.val + d.delay = i'.val := Nat.sub_add_cancel h'.1
      have f' := z a' i' g' prev ⟨h',hp⟩
      exact ⟨f'.1,f'.2.1,fun q hq => (z a' i' g' q ⟨h',hq⟩).2.2⟩
    · simp [pad,h']
  · intro i' j' h'
    obtain ⟨q,rfl,rfl⟩ := step i' j' h'
    have eq := m q
    by_cases hq : d.delay ≤ q.val
    · simpa [pad,hq,q.isLt] using eq
    · simpa [pad,hq] using eq
  · intro a'
    refine ⟨s a',?_⟩
    intro m'
    by_cases h' : a'=1
    · subst a'
      simpa only [pad,if_pos rfl] using o m'
    · have ne : a'.val ≠ 1 := fun e' => h' (Fin.ext e')
      simpa only [pad,if_neg h',mul_one] using k a' m' ne
  · intro i'
    by_cases h' : d.meal i' = true
    · simpa only [pad,if_pos h'] using j i' h'
    · simpa only [pad,if_neg h',true_and,eq_self_iff_true] using
        And.intro (i 0 i' ⟨by decide,h'⟩) (i 2 i' ⟨by decide,h'⟩)
theorem norm (d : Input p) (x : Plan p) (h : (gold p).feasible d x) : pad d x = x := by
  have a (i : T p) (hi : ¬ (d.delay ≤ i.val ∧ i.val < p.steps)) :
      (∀ j, x.whiteLevel i j = false) ∧ (∀ j, x.exposure j i = 0 ∧ ∀ g, x.selectedConcentration j i g = 0) := by
    simpa only [if_neg hi] using h.2.1.2.2.1 i
  have b (i : T p) (hi : ¬d.meal i = true) : x.pillOne i = 0 := by
    have f := h.2.2.2.1 i
    rw [if_neg hi] at f
    exact f.2.1
  unfold pad
  change Plan.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ = Plan.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _
  congr 1
  · funext i j
    split; rfl; exact ((a i (by assumption)).1 j).symm
  · funext j i g
    split; rfl; exact (((a i (by assumption)).2 j).2 g).symm
  · funext j i
    split; rfl; exact (((a i (by assumption)).2 j).1).symm
  · funext i
    split; rfl; exact (b i (by assumption)).symm
def onDomain (p : GParam) : ModelJudge.Model (Input p) (Plan p) ℝ :=
  { submitted p with observe := fun d x => pad d x }
end Equiv437
open Equiv437
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (onDomain p) := by
  apply PlanGraph.equivalentOfTransfers (a:=gold p) (b:=onDomain p) rfl
  · exact fun d hd x h => ⟨x,fwd d hd x h,Equiv437.norm d x h,rfl⟩
  · exact fun d hd x h => ⟨pad d x,bwd d hd x h,rfl,rfl⟩
end
#print axioms Equiv437.fwd
#print axioms Equiv437.bwd
#print axioms Equiv437.norm
#print axioms effective

#check effective

#check Equiv437.fwd
#check Equiv437.bwd
#check Equiv437.norm
#check effective
