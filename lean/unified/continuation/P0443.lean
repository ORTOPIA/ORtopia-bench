import Submission
import PlanGraph
import Mathlib.Tactic.NormNum

namespace Freight
open SelectedFreight
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

variable {p : Parameter} (d : Input p) (x : Plan p)
theorem endpoint (hd : (model p).accepts d) (s : S p) (v : N p) :
    (∃ l, d.origin (d.leg s l) = v ∨ d.dest (d.leg s l) = v) ↔
      ∃ l, d.origin (d.leg s l) = v := by
  constructor
  · rintro ⟨l,hl|hl⟩
    · exact ⟨l,hl⟩
    · let j : L p s := ⟨(l.val+1)%p.legs s,Nat.mod_lt _ (hd.2.2.2 s).1⟩
      exact ⟨j, ((hd.2.2.2 s).2.1 l j rfl).symm.trans hl⟩
  · rintro ⟨l,hl⟩
    exact ⟨l,Or.inl hl⟩
theorem bit_eq (s : S p) (k : K p) :
    ((x.frequency s k : ℝ) = ∑ b : Digit p s k, (2 : ℝ)^b.val*
       (if x.frequencyBit s k b then (1:ℝ) else 0)) ↔
    (x.frequency s k = ∑ b : Digit p s k, (2 : ℕ)^b.val*
       (if x.frequencyBit s k b then (1:ℕ) else 0)) := by
  rw [← Nat.cast_inj (R := ℝ) (m := x.frequency s k)]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    apply_ite (Nat.cast : ℕ → ℝ),Nat.cast_one,Nat.cast_zero]
theorem cargo (a : A p) (s : S p) :
    (∑ l, (if d.uses s a l then (1:ℝ) else 0)*d.demand a) =
     d.demand a*(∑ l, if d.uses s a l then (1:ℝ) else 0) := by
  rw [← Finset.sum_mul,mul_comm]
theorem feq (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,endpoint d hd]
  constructor
  · rintro ⟨k,f,h⟩
    refine ⟨fun a => ⟨(h a).1,(h a).2.1,fun s u => ((h a).2.2.2.2.2 s u).1,(h a).2.2.1⟩,
      k,fun s u => ⟨(f s u).1,(f s u).2.1⟩,fun a => (h a).2.2.2.1,
      fun s u => (f s u).2.2.2,?_,?_,fun a s u => ((h a).2.2.2.2.2 s u).2.2,?_,?_⟩
    · intro a s u
      rw [← cargo]
      exact ((h a).2.2.2.2.2 s u).2.1
    · intro s u
      have he := (bit_eq x s u).mp (f s u).2.2.1
      refine ⟨he,fun z => he.trans ?_⟩
      exact Finset.sum_eq_zero fun b _ => False.elim (by have hb := b.isLt; omega)
    · intro a
      have g := (h a).2.2.2.2.1 none
      refine ⟨?_,g.1,sub_nonneg.mpr g.1,g.2⟩
      exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun u _ =>
        mul_nonneg (by split <;> simp) (Nat.cast_nonneg _)
    · intro a j
      have g := (h a).2.2.2.2.1 (some j)
      exact ⟨g.1,sub_nonneg.mpr g.1,g.2⟩
  · rintro ⟨h,k,f,w,c,a,e,t,o,m⟩
    refine ⟨k,fun s u => ⟨(f s u).1,(f s u).2,(bit_eq x s u).mpr (e s u).1,c s u⟩,?_⟩
    intro i
    refine ⟨(h i).1,(h i).2.1,(h i).2.2.2,w i,?_,?_⟩
    · rintro (_|j)
      · exact ⟨(o i).2.1,(o i).2.2.2⟩
      · exact ⟨(m i j).1,(m i j).2.2⟩
    · intro s u
      refine ⟨(h i).2.2.1 s u,?_,t i s u⟩
      exact (a i s u).trans_eq (cargo d i s).symm

theorem veq (hd : (model p).accepts d) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,endpoint d hd,← Finset.mul_sum]
  rfl
end
end Freight
open Freight
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  constructor
  · rintro ⟨y,hy,hx,hv⟩
    exact ⟨y,(feq d y hd).mp hy,hx,(veq d y hd).symm.trans hv⟩
  · rintro ⟨y,hy,hx,hv⟩
    have ok := (feq d y hd).mpr hy
    exact ⟨y,ok,hx,(veq d y hd).trans hv⟩
#print axioms verified
