import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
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


private def serve (x : Plan p) (k : K p) (i : R p) : Nat :=
  b (x.last k i) + ∑ a : Pair p, if a.val.1 = i then b (x.between k a) else 0

private def M (d : Input p) : ℝ := Classical.epsilon
  (fun v : ℝ => (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v)

private lemma Mex (d : Input p) (hd : (model p).accepts d) :
    (∃ i, M d = d.deadline i) ∧ ∀ i, d.deadline i ≤ M d := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ d.deadline
    ⟨⟨0,hd.1⟩,Finset.mem_univ _⟩
  exact Classical.epsilon_spec (p := fun v : ℝ => (∃ i,v = d.deadline i) ∧ ∀ i,d.deadline i ≤ v)
    ⟨_,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩

private lemma intle (a c : ℤ) : a ≤ c ↔ (a : ℝ) ≤ c := by exact_mod_cast Iff.rfl
private lemma ii (q : Prop) [Decidable q] (z : ℕ) :
    (if q then (z:ℝ) else 0) = ((if q then z else 0 : ℕ) : ℝ) := by split <;> simp

private lemma valEq (d : Input p) (x : Plan p) (s : K p → R p → Nat) (m : ℝ) :
    (model p).value d x = (submitted p).value d (x,s,m) := by
  simp only [model,submitted]
  expandHidden WholeReference.bit
  simp only [bcast,Finset.sum_add_distrib,← Finset.mul_sum,b,R,K]
  ac_rfl

private lemma feasEq (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d (x,serve x,M d) := by
  simp only [model,submitted]
  expandHidden WholeReference.served
  expandHidden WholeReference.bit
  simp only [ge_iff_le,intle,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,bcast,ii,
    ← Nat.cast_sum,← Nat.cast_add,← Nat.cast_mul,Nat.cast_inj,Nat.cast_eq_one]
  constructor
  · rintro ⟨A,B,C,D,E,F,G,H,I⟩
    have mn : 0 ≤ M d := by
      let i : R p := ⟨0,hd.1⟩
      have ex : ∃ k, serve x k i ≠ 0 := by
        by_contra hn
        have h0 : ∀ k,serve x k i = 0 := by intro k; by_contra h; exact hn ⟨k,h⟩
        have hs : (∑ k,serve x k i) = 1 := A i
        simp [h0] at hs
      obtain ⟨k,hk⟩ := ex
      have hl : serve x k i ≤ 1 := by
        rw [← show (∑ k,serve x k i) = 1 from A i]
        exact Finset.single_le_sum (f:=fun k => serve x k i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have hv : x.station k ≤ d.deadline i + M d * (1-(serve x k i : ℝ)) := (G k i).2.2.2.2.1
      rw [show serve x k i = 1 by omega] at hv
      simp at hv
      exact le_trans (H k).2.2.2 (le_trans hv ((Mex d hd).2 i))
    refine ⟨⟨mn,Mex d hd⟩,fun k i => Nat.add_comm _ _,fun k => (D k).1,B,A,?_,fun k => (D k).2,
      fun i k => E k i,F,fun k i => (G k i).1,fun k i => (G k i).2.1,
      fun k i => ⟨(G k i).2.2.1,(G k i).2.2.2.1⟩,fun k i => (G k i).2.2.2.2.1,
      fun k => (H k).1,fun k => (H k).2.1,
      ⟨fun k => ⟨(H k).2.2.1,(H k).2.2.2,fun i => (G k i).2.2.2.2.2.2⟩,
      fun i => ⟨(I i).2.1,(I i).2.2,Nat.zero_le _⟩⟩,
      fun i k => (G k i).2.2.2.2.2.1,fun i => (I i).1⟩
    intro k
    exact ⟨(C k).1.symm,(C k).2.symm,by split <;> decide⟩
  · rintro ⟨_,_,D,B,A,C,J,E,F,L,P,Q,Z,O,R,⟨U,V⟩,W,Y⟩
    exact ⟨A,B,fun k => ⟨(C k).1.symm,(C k).2.1.symm⟩,fun k => ⟨D k,J k⟩,fun k i => E i k,F,
      fun k i => ⟨L k i,P k i,(Q k i).1,(Q k i).2,Z k i,W i k,(U k).2.2 i⟩,
      fun k => ⟨O k,R k,(U k).1,(U k).2.1⟩,fun i => ⟨Y i,(V i).1,(V i).2.1⟩⟩

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers (a := model p) (b := submitted p) rfl
  · intro d hd x hx
    exact ⟨(x,serve x,M d),(feasEq d hd x).mp hx,rfl,(valEq d x _ _).symm⟩
  · rintro d hd ⟨x,s,m⟩ hx
    have hs : s = serve x := by
      funext k i
      exact (hx.2.1 k i).trans (Nat.add_comm _ _)
    have hm : m = M d := by
      obtain ⟨i,hi⟩ := hx.1.2.1
      obtain ⟨j,hj⟩ := (Mex d hd).1
      exact le_antisymm (hi.trans_le ((Mex d hd).2 i)) (hj.trans_le (hx.1.2.2 j))
    subst s m
    exact ⟨x,(feasEq d hd x).mpr hx,rfl,valEq d x _ _⟩
#print axioms verified
end
