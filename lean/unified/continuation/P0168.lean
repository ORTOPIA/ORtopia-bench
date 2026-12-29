import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {p : Parameter}

private lemma countBlock (t : Period p) (n : Nat) (hn : t.val + n ≤ p.extraPeriods+1) :
    (∑ i : Period p, if i.val ≥ t.val ∧ i.val+1 ≤ t.val+n then 1 else 0 : Nat) = n := by
  rw [← Finset.sum_filter]
  have e : (∑ _ : Fin n, (1:Nat)) = n := by simp
  refine Eq.trans ?_ e
  apply Finset.sum_bij (fun i h => (⟨i.val-t.val,by
    have := (Finset.mem_filter.mp h).2
    omega⟩ : Fin n))
  · exact fun _ _ => Finset.mem_univ _
  · intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have h := congrArg Fin.val he
    dsimp at h
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨t.val+j.val,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Fin.ext ?_⟩
    · change t.val + j.val ≥ t.val ∧ t.val+j.val+1 ≤ t.val+n
      omega
    · dsimp; omega
  · exact fun _ _ => rfl

private lemma sumFull (v : Period p → ℝ) (hv : ∀ i,0 ≤ v i ∧ v i ≤ 1)
    (A : Period p → Prop) [DecidablePred A] (flag : Bool) (n : Nat)
    (hc : (∑ i, if A i then 1 else 0 : Nat) = n) :
    ((n:ℝ)*bit flag ≤ ∑ i, if A i then v i else 0) ↔
    ∀ i, A i → flag = true → v i = 1 := by
  subst n
  rw [← Finset.sum_filter,← Finset.sum_filter]
  let s := Finset.univ.filter A
  cases flag
  · simp only [bit,Bool.false_eq_true,if_false,mul_zero,false_implies,implies_true,iff_true]
    exact Finset.sum_nonneg fun i _ => (hv i).1
  · simp only [bit,if_true,mul_one,true_implies,Nat.cast_sum,Nat.cast_one]
    constructor
    · intro h i hi
      apply le_antisymm (hv i).2
      by_contra hh
      exact not_lt_of_ge h (Finset.sum_lt_sum (fun j _ => (hv j).2)
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,lt_of_not_ge hh⟩)
    · intro h
      exact Finset.sum_le_sum (fun i hi => le_of_eq (h i (Finset.mem_filter.mp hi).2).symm)

private lemma window (t : Period p) (n : Nat) (flag : Bool) (v : Period p → ℝ)
    (hv : ∀ i,0 ≤ v i ∧ v i ≤ 1) :
    (∀ i : Period p, t ≤ i → i.val < t.val+n → flag = true → v i = 1) ↔
    let m := (∑ i : Period p, if i.val ≥ t.val then 1 else 0 : Nat)
    (m ≥ n → (n:ℝ)*bit flag ≤ ∑ i : Period p, if i.val ≥ t.val ∧ i.val+1 ≤ t.val+n then v i else 0) ∧
    (m ≤ n → (m:ℝ)*bit flag ≤ ∑ i : Period p, if i.val ≥ t.val then v i else 0) := by
  let m := p.extraPeriods+1-t.val
  have hc : (∑ i : Period p, if i.val ≥ t.val then 1 else 0 : Nat) = m := by
    refine Eq.trans ?_ (countBlock t m (by dsimp [m];omega))
    apply Finset.sum_congr rfl
    intro i _
    simp [show i.val+1 ≤ t.val+m by dsimp [m]; omega]
  rw [hc]
  constructor
  · intro h
    constructor
    · intro hn
      refine (sumFull v hv _ _ _ (countBlock t n (by dsimp [m] at hn;omega))).mpr ?_
      exact fun i hi => h i hi.1 hi.2
    · intro hn
      refine (sumFull v hv _ _ _ hc).mpr ?_
      exact fun i hi => h i hi (by dsimp [m] at hn;omega)
  · rintro ⟨hs,hl⟩ i hi hik
    rcases le_total n m with hn|hn
    · exact (sumFull v hv _ _ _ (countBlock t n (by dsimp [m] at hn;omega))).mp (hs hn) i ⟨hi,hik⟩
    · exact (sumFull v hv _ _ _ hc).mp (hl hn) i hi

private lemma coeff (t : Period p) (f : Fin (t.val+1) → ℝ) (v : Period p → ℝ) :
  (∑ i : Fin (t.val+1), f i * v ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) t.isLt⟩) =
  ∑ s : Period p, (∑ i : Fin (t.val+1), if i.val = s.val then f i else 0) * v s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let k : Period p := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) t.isLt⟩
  rw [Finset.sum_eq_single k]
  · simp [k]
  · intro j _ hj
    rw [if_neg (fun e => hj (Fin.ext e.symm)), zero_mul]
  · simp

private lemma priorEq (f : Period p → ℝ) (v : ℝ) (t : Period p) :
    prior f v t =
    (∑ s : Period p, if s.val + 1 = t.val then f s else 0) +
      if (∀ s : Period p, s.val ≥ t.val) then v else 0 := by
  by_cases ht : t.val = 0
  · simp [prior,ht]
  · have hn : ¬(∀ s : Period p, s.val ≥ t.val) := by
      intro h
      have h0 : 0 ≥ t.val := h 0
      omega
    let k : Period p := ⟨t.val-1,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    rw [if_neg hn,add_zero,Finset.sum_eq_single k]
    · rw [if_pos (by dsimp [k];omega)]
      simp [prior,ht,k]
    · intro j _ hj
      exact if_neg (fun he => hj (Fin.ext (by dsimp [k];omega)))
    · simp

private lemma priorBit (f : Period p → Bool) (v : Bool) (t : Period p) :
    bit (prior f v t) =
    (∑ s : Period p, if s.val + 1 = t.val then bit (f s) else 0) +
      if (∀ s : Period p, s.val ≥ t.val) then bit v else 0 := by
  rw [← priorEq (fun i => bit (f i)) (bit v) t]
  simp only [prior]; split <;> rfl

private lemma rangeBit (a : Bool) : 0 ≤ bit a ∧ bit a ≤ 1 := by cases a <;> norm_num [bit]
private lemma rangeOff (a : Bool) : 0 ≤ 1 - bit a ∧ 1 - bit a ≤ 1 := by cases a <;> norm_num [bit]
private lemma oneBit (a : Bool) : bit a = 1 ↔ a = true := by cases a <;> norm_num [bit]
private lemma offBit (a : Bool) : 1 - bit a = 1 ↔ a = false := by cases a <;> norm_num [bit]
private lemma ramp (a b c d : ℝ) : -a - b ≤ c-d ↔ d-c ≤ a+b := by constructor <;> intro <;> linarith

private lemma feasEq (d : Input p) (_ : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  have hu (i : Gen p) (t : Period p) := window t (d.upTime i) (x.start i t)
    (fun s => bit (x.commit i s)) (fun s => rangeBit _)
  have hl (i : Gen p) (t : Period p) := window t (d.downTime i) (x.stop i t)
    (fun s => 1 - bit (x.commit i s)) (fun s => rangeOff _)
  simp only [oneBit] at hu
  simp only [offBit] at hl
  have hf (i : Gen p) (t : Period p) (j : Load p) (s : Period p) (h : s.val > t.val) :
      (∑ a : Fin (t.val+1), if a.val = s.val then x.coefficient i t j a else 0) = 0 := by
    exact Finset.sum_eq_zero fun a _ => if_neg (by omega)
  have hb (a : Bool) : a = false ∨ a = true := by cases a <;> simp
  change feasible d x ↔ _
  simp only [feasible,commitmentOk,hu,hl,priorBit,priorEq,flow,abs_le,neg_mul,
    ramp,dispatch,coeff]
  unfold submitted
  simp only [bit,zero_sub,ge_iff_le,Gen,Period,Vertex,Load,mul_left_comm,mul_assoc,mul_comm]
  constructor
  · rintro ⟨C,Z,B,F,P⟩
    refine ⟨fun _ _ => hb _,fun _ _ => hb _,fun _ _ => hb _,fun i t => (C i t).1,hf,
      ?_,fun r => ⟨P r,B r,F r,?_⟩⟩
    · exact fun i t => ⟨(C i t).2.1.1,(C i t).2.1.2,(C i t).2.2⟩
    · rw [Finset.sum_comm]
      exact Z r
  · rintro ⟨_,_,_,C,_,W,X⟩
    refine ⟨?_,?_,fun r => (X r).2.1,fun r => (X r).2.2.1,fun r => (X r).1⟩
    · exact fun i t => ⟨C i t,⟨(W i t).1,(W i t).2.1⟩,(W i t).2.2⟩
    · intro r
      rw [Finset.sum_comm]
      exact (X r).2.2.2

private lemma valEq (d : Input p) (_ : (model p).accepts d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,bit]
  rw [Finset.sum_comm]
theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mp hx,rfl,(valEq d hd x).symm⟩
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mpr hx,rfl,valEq d hd x⟩
#print axioms verified
end
