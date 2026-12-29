import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
elab "expandHidden " n:ident : tactic => do
  let nm := Lean.Name.num `_private.WholeReference 0 ++ n.getId
  Lean.Elab.Tactic.deltaTarget #[nm]

variable {p : Parameter}

private def b (t : Bool) : Nat := if t then 1 else 0

private lemma bcast (t : Bool) :
    (if t then 1 else 0 : ℝ) = (b t : ℝ) := by cases t <;> simp [b]

private lemma root (u v : ℝ) :
    Classical.epsilon (fun z : ℝ => 0 ≤ z ∧ z*z = u^2 + v^2) = Real.sqrt (u^2 + v^2) := by
  have e : ∃ z : ℝ, 0 ≤ z ∧ z*z = u^2+v^2 :=
    ⟨_, Real.sqrt_nonneg _, Real.mul_self_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg v))⟩
  have h := Classical.epsilon_spec e
  exact (Real.sqrt_eq_iff_mul_self_eq (add_nonneg (sq_nonneg u) (sq_nonneg v)) h.1).mpr h.2 |>.symm

private lemma existsHit (f : L p → Bool) (h : (∑ i,b (f i)) = 1) : ∃ i, f i = true := by
  by_contra hn
  have z : ∀ i, f i ≠ true := fun i ht => hn ⟨i,ht⟩
  simp [b,z] at h

private lemma twoFocal (x : Plan p) (h0 : x.assign 0 0 = true)
    (h : ∀ i, x.truckArc i i = false ∧ (∑ j, b (x.truckArc i j)) = b (x.assign i i) ∧
      (∑ j, b (x.truckArc j i)) = b (x.assign i i)) :
    2 ≤ ∑ i,b (x.assign i i) := by
  have h1 := (h 0).2.1
  rw [h0] at h1
  obtain ⟨j,hj⟩ := existsHit (x.truckArc 0) h1
  have hj0 : j ≠ 0 := by intro he; subst j; rw [(h 0).1] at hj; cases hj
  have hl : b (x.truckArc 0 j) ≤ ∑ i, b (x.truckArc i j) :=
    Finset.single_le_sum (f := fun i => b (x.truckArc i j)) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [(h j).2.2,hj] at hl
  have hsub : ({j,0} : Finset (L p)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun i => b (x.assign i i))
  rw [Finset.sum_insert (by simp [hj0]),Finset.sum_singleton] at hle
  dsimp only at hle
  rw [h0] at hle
  change 1 ≤ _ at hl
  change b (x.assign j j) + 1 ≤ ∑ i,b (x.assign i i) at hle
  omega

private lemma intle (a c : ℤ) : a ≤ c ↔ (a : ℝ) ≤ c := by exact_mod_cast Iff.rfl
private lemma ibcast (t : Bool) : ((if t then 1 else 0 : ℤ) : ℝ) = (b t : ℝ) := by
  cases t <;> simp [b]

private lemma valEq (d : Input p) (_ : (model p).accepts d) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted]
  expandHidden WholeReference.bit
  expandHidden WholeReference.air
  expandHidden WholeReference.road
  simp only [root,mul_comm]

private lemma feasEq (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [model,submitted]
  expandHidden WholeReference.bit
  expandHidden WholeReference.air
  simp only [intle,ibcast,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    Int.cast_one,bcast,root,← Nat.cast_sum,Nat.cast_le,Nat.cast_inj,Nat.cast_eq_one,ge_iff_le]
  constructor
  · rintro ⟨cap,assign,one,h0,count,num,dist,road,ord,mtz⟩
    refine ⟨ord,one,assign,?_,cap,twoFocal x h0 road,num,?_,?_,?_,
      fun i => (road i).1,fun i => (road i).2,mtz⟩
    · intro i hi
      rw [show i = 0 from Fin.ext hi]
      exact h0
    · intro j _
      exact_mod_cast count j
    · intro i j
      rw [mul_comm]
      exact dist i j
    · intro i hi
      obtain ⟨j,hj⟩ := existsHit (x.assign i) (one i)
      have h := dist i j
      simp [hj,hi,b] at h
      have ne : 0 ≤ (d.xCoord i - d.xCoord j)^2 + (d.yCoord i - d.yCoord j)^2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have he := Real.sq_sqrt ne
      rw [le_antisymm h (Real.sqrt_nonneg _)] at he
      have heq : i = j := hd.2.1 (Prod.ext (by nlinarith [sq_nonneg (d.yCoord i - d.yCoord j)])
        (by nlinarith [sq_nonneg (d.xCoord i - d.xCoord j)]))
      exact heq.symm ▸ hj
  · rintro ⟨ord,one,assign,h0,cap,_,num,count,dist,_,road,flow,mtz⟩
    refine ⟨cap,assign,one,h0 0 rfl,?_,num,?_,fun i => ⟨road i,flow i⟩,ord,mtz⟩
    · intro j
      by_cases hj : x.assign j j = true
      · exact_mod_cast count j hj
      · have hf (i : L p) : x.assign i j ≠ true := by
          intro hc
          have he := assign i j
          simp [hj,hc] at he
        simp [b,hf]
        exact add_nonneg (Nat.cast_nonneg _) zero_le_one
    · intro i j
      rw [mul_comm]
      exact dist i j
theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mp hx,rfl,(valEq d hd x).symm⟩
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mpr hx,rfl,valEq d hd x⟩
#print axioms verified
end
