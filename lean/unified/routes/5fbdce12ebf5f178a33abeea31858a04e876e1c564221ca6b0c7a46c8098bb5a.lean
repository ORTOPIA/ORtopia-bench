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
namespace Network34
def B (b : Bool) : ℝ := if b then 1 else 0
theorem bij {a b : Bool} (h : B a = B b) : a = b := by
  cases a <;> cases b <;> norm_num [B] at *
theorem joint {a b c : Bool} (h : B a = B b * B c) : a = (b && c) := by
  cases a <;> cases b <;> cases c <;> norm_num [B] at *
theorem castB (a : Bool) : (if a then (1:ℝ) else 0) = B a := rfl
theorem bound (a : Bool) : B a ≤ 1 := by cases a <;> norm_num [B]
theorem cone1 (q a b : ℝ)
    (h : Real.sqrt ((q-b)*(q-b)+4*(a*a)) ≤ q+b ∧ 0 ≤ q+b) :
    0 ≤ q+b ∧ (q-b)^2+(2*a)^2 ≤ (q+b)^2 := by
  refine ⟨h.2,?_⟩
  have z := (Real.sqrt_le_iff).mp h.1
  nlinarith only [z.2]
theorem cone2 {n : ℕ} (q b : ℝ) (v : Fin n → ℝ)
    (h : Real.sqrt ((1-q-b)*(1-q-b)+4*(∑ j,v j*v j)) ≤ 1-q+b ∧ 0 ≤ 1-q+b) :
    0 ≤ 1-q+b ∧ (1-q-b)^2+(∑ j,(2*v j)^2) ≤ (1-q+b)^2 := by
  refine ⟨h.2,?_⟩
  have z := (Real.sqrt_le_iff).mp h.1
  have e : (∑ j,(2*v j)^2) = 4*(∑ j,v j*v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  nlinarith only [z.2]
theorem cov (a b c t : ℝ) (h : t ≥ a+b*c-b) : a+b*(c-1) ≤ t := by linarith

theorem forward (p : GParam) (d : GInput p) (x : GPlan p) (hx : (submitted p).feasible d x) :
    (gold p).feasible d x := by
  simp only [submitted,castB] at hx
  obtain ⟨f4,f5,f6,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,
    f26,f27,f28,off⟩ := hx
  have len (t : T p) (r : R p) :
      (if d.candidate t r then d.length r * B (x.chosen t r) else 0) = d.length r * B (x.chosen t r) := by
    cases e : d.candidate t r
    · simp [(off t r e).1,B]
    · simp
  have ch (t : T p) (r : R p) :
      (if d.candidate t r then B (x.chosen t r) else 0) = B (x.chosen t r) := by
    cases e : d.candidate t r
    · simp [(off t r e).1,B]
    · simp
  have serve (t : T p) (r : R p) (c : ℝ) :
      (if d.candidate t r then c * x.served t r else 0) = c * x.served t r := by
    cases e : d.candidate t r
    · simp [(off t r e).2]
    · simp
  simp only [len] at f8 f27
  simp only [ch] at f5
  simp only [serve] at f18 f19
  refine ⟨?_,?_,?_,?_,fun i => ⟨f18 i,(f24 i).symm⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have a := f4 i
    have b := f10 i
    have g := f14 i
    rw [mul_comm (B (x.reaches i))] at b
    rw [← sq] at g
    exact ⟨a.1.1,le_trans a.1.2 (bound _),a.1.2,bij (f9 i),b.1,b.2,joint (f11 i),
      cone1 _ _ _ (f15 i),cone2 (x.fraction i) (x.beta i)
       (fun j => ∑ k,d.covarianceRoot i j k * B (x.cover i k)) (f16 i),
      f13 i,g,a.2.1,le_trans a.2.1 a.2.2.1,a.2.2.1,a.2.2.2⟩
  · intro i j h
    have g := f8 i j
    rw [dif_pos h] at g
    exact ⟨cov _ _ _ _ g.1,g.2⟩
  · intro i j k
    have e := joint (f12 i j k).1
    have a := joint (f12 i j k).2
    rw [e,Bool.and_comm _ (x.jointOpen i),← Bool.and_assoc] at a
    exact ⟨e,a⟩
  · intro t r
    refine ⟨off t r,fun e => ⟨(f17 t r e).1,?_⟩⟩
    intro i hi
    have g := (f17 t r e).2 i hi
    exact ⟨(le_min_iff.mp g.2).1,(le_min_iff.mp g.2).2,g.1⟩
  · simp only [Finset.mul_sum,← mul_assoc] 
    simpa only [Finset.mul_sum,← mul_assoc] using f19
  · intro l
    have v := f21 l
    exact ⟨v.1,le_trans (abs_nonneg _) v.2,abs_le.mp v.2⟩
  · intro n
    have v := f20 n
    exact ⟨f22 n,v.1.1,v.1.2,le_trans v.1.1 v.1.2,v.2.1.1,v.2.1.2,v.2.2,f23 n⟩
  · intro t
    have v := f27 t
    simp only [Bool.and_eq_true]
    exact ⟨f5 t,f26 t,v⟩
  · intro t r h
    have u := f25 t r h
    simp only [h,true_and] at u
    refine ⟨u,?_⟩
    intro i hi
    have v := f28 r i
    rw [if_pos (show ∃ a, d.candidate a r = true ∧ d.needs a r i = true from ⟨t,h,hi⟩)] at v
    exact ⟨f6 t r i ⟨h,hi⟩,v.1.1,v.2.1.1,v.2.1.2,v.2.2.2,v.2.2.1⟩
  · intro r i h
    have v := f28 r i
    rw [if_neg (show ¬ ∃ a, d.candidate a r = true ∧ d.needs a r i = true from fun ⟨a,e⟩ => h a e)] at v
    exact v


theorem band (a b : Bool) : B (a && b) = B a*B b := by
  cases a <;> cases b <;> norm_num [B]
theorem rev1 (q a b : ℝ)
    (h : 0 ≤ q+b ∧ (q-b)^2+(2*a)^2 ≤ (q+b)^2) :
    Real.sqrt ((q-b)*(q-b)+4*(a*a)) ≤ q+b ∧ 0 ≤ q+b := by
  exact ⟨Real.sqrt_le_iff.mpr ⟨h.1, by nlinarith only [h.2]⟩,h.1⟩
theorem rev2 {n : ℕ} (q b : ℝ) (v : Fin n → ℝ)
    (h : 0 ≤ 1-q+b ∧ (1-q-b)^2+(∑ j,(2*v j)^2) ≤ (1-q+b)^2) :
    Real.sqrt ((1-q-b)*(1-q-b)+4*(∑ j,v j*v j)) ≤ 1-q+b ∧ 0 ≤ 1-q+b := by
  have e : (∑ j,(2*v j)^2) = 4*(∑ j,v j*v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e] at h
  exact ⟨Real.sqrt_le_iff.mpr ⟨h.1, by nlinarith only [h.2]⟩,h.1⟩
theorem covr (a b c t : ℝ) (h : a+b*(c-1) ≤ t) : t ≥ a+b*c-b := by linarith

theorem reverse (p : GParam) (d : GInput p) (x : GPlan p) (hx : (gold p).feasible d x) :
    (submitted p).feasible d x := by
  obtain ⟨a,b,c,r,s,e,g,h,j,k,u⟩ := hx
  have off := fun t w => (r t w).1
  have len (t : T p) (r : R p) :
      (if d.candidate t r then d.length r * B (x.chosen t r) else 0) = d.length r * B (x.chosen t r) := by
    cases e : d.candidate t r
    · simp [(off t r e).1,B]
    · simp
  have ch (t : T p) (r : R p) :
      (if d.candidate t r then B (x.chosen t r) else 0) = B (x.chosen t r) := by
    cases e : d.candidate t r
    · simp [(off t r e).1,B]
    · simp
  have serve (t : T p) (r : R p) (c : ℝ) :
      (if d.candidate t r then c * x.served t r else 0) = c * x.served t r := by
    cases e : d.candidate t r
    · simp [(off t r e).2]
    · simp

  simp only [submitted,castB,len,ch,serve]
  refine ⟨?_,fun t => (j t).1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i => (s i).1,?_,?_,?_,fun n => (h n).1,fun n => (h n).2.2.2.2.2.2.2,
    fun i => (s i).2.symm,?_,fun t => (j t).2.1,?_,?_,off⟩
  · intro i
    obtain ⟨l,_,m,_,_,_,_,_,_,_,_,q,_,z⟩ := a i
    exact ⟨⟨l,m⟩,q,z⟩
  · rintro t w i ⟨ht,hi⟩
    exact ((k t w ht).2 i hi).1
  · intro i v
    split
    · next he =>
      have hc := b i v he
      exact ⟨covr _ _ _ _ hc.1,hc.2⟩
    · trivial
  · intro i; rw [(a i).2.2.2.1]
  · intro i
    rw [mul_comm (B (x.reaches i))]
    exact ⟨(a i).2.2.2.2.1,(a i).2.2.2.2.2.1⟩
  · intro i; rw [(a i).2.2.2.2.2.2.1,band]
  · intro i v w
    obtain ⟨q,z⟩ := c i v w
    rw [q,z,Bool.and_assoc,Bool.and_comm (x.jointOpen i),band,band,band]
    exact ⟨rfl,rfl⟩
  · intro i; exact (a i).2.2.2.2.2.2.2.2.2.1
  · intro i; rw [← sq]; exact (a i).2.2.2.2.2.2.2.2.2.2.1
  · intro i; exact rev1 _ _ _ (a i).2.2.2.2.2.2.2.1
  · intro i
    exact rev2 (x.fraction i) (x.beta i) (fun l => ∑ m,d.covarianceRoot i l m*B (x.cover i m))
      (a i).2.2.2.2.2.2.2.2.1
  · intro t w he
    have v := (r t w).2 he
    refine ⟨v.1,fun i hi => ?_⟩
    obtain ⟨l,m,n⟩ := v.2 i hi
    exact ⟨n,le_min l m⟩
  · simpa only [Finset.mul_sum,← mul_assoc] using e
  · intro n
    have v := (h n).2
    exact ⟨⟨v.1,v.2.1⟩,⟨v.2.2.2.1,v.2.2.2.2.1⟩,v.2.2.2.2.2.1⟩
  · intro l
    exact ⟨(g l).1,abs_le.mpr (g l).2.2⟩
  · intro t w ht
    simp only [ht,true_and]
    exact (k t w ht).1
  · intro t
    have v := (j t).2.2
    simp only [Bool.and_eq_true] at v
    exact v
  · intro w i
    split
    · next ht =>
      obtain ⟨t,ht,hi⟩ := ht
      obtain ⟨_,l,m,n,o,z⟩ := (k t w ht).2 i hi
      refine ⟨⟨l,?_⟩,⟨m,n⟩,z,o⟩
      linarith only [z,o]
    · next ht =>
      exact u w i (fun t e => ht ⟨t,e⟩)

end Network34
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  have eq (d : GInput p) (x : GPlan p) : (gold p).value d x = (submitted p).value d x := by
    dsimp only [gold,WholeReference.model,submitted]
    ring
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h; exact ⟨x,Network34.reverse p d x h,rfl,(eq d x).symm⟩
  · intro d _ x h; exact ⟨x,Network34.forward p d x h,rfl,eq d x⟩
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
